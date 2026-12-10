import SeedConjugacy

/-! Cyclic-conjugacy reflection under a simultaneous change of surface and exterior markings. -/
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.ReflectionTransfer
open Function Amalgam CurveRecovery
universe u
variable {P P' G G' : Type*} [Group P] [Group P'] [Group G] [Group G']

theorem pull (f : P →* G) (g : P' →* G') (S : P ≃* P') (A : G ≃* G')
    (square : ∀ z, A (f z)=g (S z)) (d : P) (reflects : reflectsCyclicConjugates g (S d)) :
    reflectsCyclicConjugates f d := by
  have eqn (q x : G) : A (MulAut.conj q x)=MulAut.conj (A q) (A x) := by simp [MulAut.conj_apply]
  intro q incl
  have landed : MulAut.conj q (f d) ∈ f.range := incl (Subgroup.mem_zpowers _)
  obtain ⟨z,hz⟩ := landed
  have land : Subgroup.zpowers (MulAut.conj (A q) (g (S d))) ≤ g.range := by
    apply Subgroup.zpowers_le.mpr
    exact ⟨S z,((square z).symm.trans (congrArg A hz)).trans ((eqn _ _).trans (congrArg _ (square d)))⟩
  obtain ⟨u,hu⟩:=reflects (A q) land
  refine ⟨S.symm u,?_⟩
  let a := Subgroup.zpowers (MulAut.conj q (f d))
  let b := Subgroup.zpowers (MulAut.conj (f (S.symm u)) (f d))
  have im : a.map A.toMonoidHom=b.map A.toMonoidHom := by
    simpa only [a,b,MonoidHom.map_zpowers,MulEquiv.coe_toMonoidHom,eqn,square,MulEquiv.apply_symm_apply] using hu
  have eq := congrArg (Subgroup.comap A.toMonoidHom) im
  simpa only [Subgroup.comap_map_eq_self_of_injective (f:=A.toMonoidHom) A.injective] using eq

variable {X Y E : Type u} [Group X] [Group Y] [Group E] {m m' : E →* X} (k : E →* Y)
def change (h : m=m') : GroupPushout m k ≃* GroupPushout m' k := h ▸ MulEquiv.refl _
theorem change_left (h : m=m') (x : X) : change k h (left m k x)=left m' k x := by subst m'; rfl
theorem change_right (h : m=m') (y : Y) : change k h (right m k y)=right m' k y := by subst m'; rfl

open RecognizedTower VerticalSeed DoubleEmbedding SurgerySpan
variable {U : Type*} [Group U] {a k : MarkedGroup} (f : Horizontal U a)
    (C : Subgroup U) (γ : Multiplicative ℤ ≃* C) (kn : KnotDatum k)

/-- It suffices to identify the genuine page maps on the two copies; van
Kampen gives equality on the entire closed surface group. -/
theorem via_double (ρ : P →* G) (S : P ≃* Double C) (A : G ≃* amb (k:=k) f C γ)
    (top : ∀ u, A (ρ (S.symm (left C.subtype C.subtype u))) = L (k:=k) f C γ (f.ι u))
    (bottom : ∀ u, A (ρ (S.symm (right C.subtype C.subtype u))) = MulAut.conj (lon f C γ kn) (L (k:=k) f C γ (f.ι u)))
    (d : P) (x y : U) (eqn : S d=left C.subtype C.subtype x * right C.subtype C.subtype y)
    (hx : x∉C) (hy : y∉C) : reflectsCyclicConjugates ρ d := by
  let g := (even f C γ kn).ι
  have h : (A.toMonoidHom.comp ρ).comp S.symm.toMonoidHom=g := by
    apply Monoid.PushoutI.hom_ext_nonempty
    rintro (_|_) <;> apply MonoidHom.ext <;> intro u
    · change A (ρ (S.symm (left C.subtype C.subtype u)))=_
      rw [top]
      change _=extension f C γ kn (embed C (left C.subtype C.subtype u))
      rw [embed_left,extension_base]
    · change A (ρ (S.symm (right C.subtype C.subtype u)))=_
      rw [bottom]
      change _=extension f C γ kn (embed C (right C.subtype C.subtype u))
      simp only [embed_right,MulAut.conj_apply,map_mul,map_inv,extension_stable,extension_base]
  apply pull ρ g S A _ d
  · rw [eqn]; exact even_reflection f C γ kn x y hx hy
  · intro u
    have hh := DFunLike.congr_fun h (S u)
    change A (ρ (S.symm (S u)))=g (S u) at hh
    rw [MulEquiv.symm_apply_apply] at hh
    exact hh
end EmbeddedSurfaces.ReflectionTransfer
#print axioms EmbeddedSurfaces.ReflectionTransfer.pull
#print axioms EmbeddedSurfaces.ReflectionTransfer.change_left
#print axioms EmbeddedSurfaces.ReflectionTransfer.change_right
#print axioms EmbeddedSurfaces.ReflectionTransfer.via_double
