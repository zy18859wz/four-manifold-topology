import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! # Embedding the double in a centralizer extension

The algebraic double occurring in the even-genus case of §5 embeds in the
one-generator centralizer extension of its vertex. The proof uses an
action on the double itself. The new generator exchanges its two halves,
so the restricted action is the faithful left regular action of the double.
-/

namespace EmbeddedSurfaces.DoubleEmbedding
open Amalgam
variable {U : Type u} [Group U] (C : Subgroup U)

abbrev Double := GroupPushout C.subtype C.subtype
private abbrev i₁ := left C.subtype C.subtype
private abbrev i₂ := right C.subtype C.subtype

/-- An equality of maps out of a binary amalgam can be checked on both vertices. -/
private theorem hom_ext {A B : Type u} {H V : Type*} [Group A] [Group B] [Group H] [Group V]
    {l : H →* A} {j : H →* B} {f g : GroupPushout l j →* V}
    (h₁ : ∀ x, f (left l j x) = g (left l j x))
    (h₂ : ∀ x, f (right l j x) = g (right l j x)) : f = g := by
  apply Monoid.PushoutI.hom_ext_nonempty
  rintro (_ | _)
  · exact MonoidHom.ext h₁
  · exact MonoidHom.ext h₂

private def swapHom : Double C →* Double C :=
  lift C.subtype C.subtype (i₂ C) (i₁ C) <| MonoidHom.ext fun c =>
    (edge_identification C.subtype C.subtype c).symm

private theorem swap_left (x : U) : swapHom C (i₁ C x) = i₂ C x := by simp [swapHom, i₁, i₂]
private theorem swap_right (x : U) : swapHom C (i₂ C x) = i₁ C x := by simp [swapHom, i₁, i₂]

private def flip : Double C ≃* Double C :=
  let f := swapHom C
  have inv : Function.LeftInverse f f := by
    have eqn : f.comp f = MonoidHom.id _ := hom_ext
      (fun x => (congrArg f (swap_left C x)).trans (swap_right C x))
      (fun x => (congrArg f (swap_right C x)).trans (swap_left C x))
    exact DFunLike.congr_fun eqn
  { f with invFun := f, left_inv := inv, right_inv := inv }

private abbrev Zc := Multiplicative ℤ
private abbrev j₀ := MonoidHom.inl C Zc

/-- Add one copy of ℤ that centralizes the specified subgroup. -/
abbrev Extension := GroupPushout C.subtype (j₀ C)
/-- The original vertex in the centralizer extension. -/
abbrev incl := left C.subtype (j₀ C)
private abbrev prodVertex := right C.subtype (j₀ C)
/-- The positive generator of the adjoined cyclic factor. -/
abbrev stable : Extension C := prodVertex C (1, Multiplicative.ofAdd 1)

private theorem stable_conj (c : C) : MulAut.conj (stable C) (incl C c) = incl C c := by
  change MulAut.conj (stable C) (left C.subtype (j₀ C) (C.subtype c)) = _
  rw [edge_identification]
  simp [MulAut.conj_apply, stable, prodVertex, j₀, ← map_inv, ← map_mul]
  exact (edge_identification C.subtype (j₀ C) c).symm

/-- The first copy is included, and the second is included after conjugation
by the new generator. -/
def embed : Double C →* Extension C :=
  lift C.subtype C.subtype (incl C) ((MulAut.conj (stable C)).toMonoidHom.comp (incl C))
    (MonoidHom.ext fun c => (stable_conj C c).symm)

theorem embed_left (x : U) : embed C (left C.subtype C.subtype x) = incl C x := by
  simp [embed]

theorem embed_right (x : U) : embed C (right C.subtype C.subtype x) =
    MulAut.conj (stable C) (incl C x) := by simp [embed]

private abbrev regular := MulAction.toPermHom (Double C) (Double C)

private theorem flip_commutes (c : C) :
    Commute (regular C (i₁ C c)) (flip C).toEquiv := by
  apply Equiv.ext
  intro x
  change i₁ C c * flip C x = flip C (i₁ C c * x)
  rw [map_mul]
  exact congrArg (· * flip C x)
    ((edge_identification C.subtype C.subtype c).trans (swap_left C c).symm)

private def rightAction : C × Zc →* Equiv.Perm (Double C) :=
  ((regular C).comp ((i₁ C).comp C.subtype)).noncommCoprod
    (zpowersHom _ (flip C).toEquiv) (fun c n => (flip_commutes C c).zpow_right n.toAdd)

private def action : Extension C →* Equiv.Perm (Double C) :=
  lift C.subtype (j₀ C) ((regular C).comp (i₁ C)) (rightAction C)
    (MonoidHom.ext fun c => by
      change regular C (i₁ C c) = regular C (i₁ C c) * ((flip C).toEquiv ^ (0 : ℤ))
      simp)

private theorem action_incl (x : U) : action C (incl C x) = regular C (i₁ C x) :=
  lift_left _ _ _ _ _ x

private theorem action_stable : action C (stable C) = (flip C).toEquiv := by
  change action C (right C.subtype (j₀ C) _) = _
  rw [action, lift_right]
  change regular C (i₁ C (1 : U)) * ((flip C).toEquiv ^ (1 : ℤ)) = _
  rw [map_one, map_one, one_mul, zpow_one]

private theorem regular_restriction : (action C).comp (embed C) = regular C := by
  apply hom_ext
  · intro x
    change action C (embed C (left C.subtype C.subtype x)) = regular C (i₁ C x)
    rw [embed, lift_left, action_incl]
  · intro x
    change action C (embed C (right C.subtype C.subtype x)) = regular C (i₂ C x)
    rw [embed, lift_right]
    change action C (stable C * incl C x * (stable C)⁻¹) = _
    rw [map_mul, map_mul, map_inv, action_stable, action_incl]
    apply Equiv.ext
    intro y
    change flip C (i₁ C x * (flip C).symm y) = i₂ C x * y
    rw [map_mul, (show flip C (i₁ C x) = i₂ C x from swap_left C x), MulEquiv.apply_symm_apply]

theorem embed_injective : Function.Injective (embed C) := by
  intro x y h
  have he : regular C x = regular C y := by
    rw [← regular_restriction]
    exact congrArg (action C) h
  simpa using congrArg (fun p : Equiv.Perm (Double C) => p 1) he

/-- The two vertex copies in the extension meet exactly in the glued subgroup. -/
theorem vertex_intersection :
    (incl C).range ⊓ (incl C).range.map (MulAut.conj (stable C)).toMonoidHom =
      C.map (incl C) := by
  have common : (i₁ C).range ⊓ (i₂ C).range =
      (Monoid.PushoutI.base (edge C.subtype C.subtype)).range :=
    Monoid.PushoutI.inf_of_range_eq_base_range
      (φ := edge C.subtype C.subtype)
      (fun i => by cases i <;> exact Subtype.val_injective)
      (show false ≠ true by decide)
  have he := congrArg (Subgroup.map (embed C)) common
  rw [Subgroup.map_inf _ _ _ (embed_injective C), MonoidHom.map_range,
    MonoidHom.map_range, MonoidHom.map_range] at he
  have hl : (embed C).comp (i₁ C) = incl C := MonoidHom.ext (embed_left C)
  have hr : (embed C).comp (i₂ C) = (MulAut.conj (stable C)).toMonoidHom.comp (incl C) :=
    MonoidHom.ext (embed_right C)
  have hb : (embed C).comp (Monoid.PushoutI.base (edge C.subtype C.subtype)) =
      (incl C).comp C.subtype := by
    apply MonoidHom.ext
    intro c
    rw [MonoidHom.comp_apply, ← Monoid.PushoutI.of_apply_eq_base _ false]
    exact embed_left C c
  simpa only [hl, hr, hb, MonoidHom.range_comp, Subgroup.range_subtype] using he

end EmbeddedSurfaces.DoubleEmbedding
