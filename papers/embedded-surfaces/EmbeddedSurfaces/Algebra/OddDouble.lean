import EmbeddedSurfaces.Algebra.DoubleEmbedding
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Tactic.Group

/-! The group-theoretic embedding underlying the odd-genus seed of Niu v2,
Proposition 5.5. A two-sheet permutation action detects the surface HNN
extension inside the successive centralizer extensions. -/
noncomputable section
namespace EmbeddedSurfaces.OddDouble
open DoubleEmbedding Amalgam

variable {U V : Type*} [Group U] [Group V]

section Extension
variable (C : Subgroup U) (f : U →* V) (s : V) (hs : ∀ c : C, Commute (f c) s)
private abbrev Zc := Multiplicative ℤ

private def productMap : C × Zc →* V :=
  (f.comp C.subtype).noncommCoprod (zpowersHom V s) (fun c n => (hs c).zpow_right n.toAdd)

/-- Universal map from a centralizer extension sending its extra generator to s. -/
def extend : Extension C →* V :=
  Amalgam.lift C.subtype (MonoidHom.inl C Zc) f (productMap C f s hs)
    (MonoidHom.ext fun c => by change f c = f c * s ^ (0 : ℤ); simp)

@[simp] theorem extend_incl (x : U) : extend C f s hs (incl C x) = f x :=
  Amalgam.lift_left _ _ _ _ _ x

theorem extend_product (c : C) (z : Zc) :
    extend C f s hs (right C.subtype (MonoidHom.inl C Zc) (c,z)) = f c * s ^ z.toAdd :=
  Amalgam.lift_right _ _ _ _ _ _

@[simp] theorem extend_stable : extend C f s hs (stable C) = s := by
  change extend C f s hs (right _ _ _) = _
  rw [extend,Amalgam.lift_right]
  change f 1 * s ^ (1 : ℤ) = s
  simp

theorem stable_commutes (c : C) : Commute (incl C c) (stable C) := by
  rw [show incl C c = right C.subtype (MonoidHom.inl C Zc) (c,1) from edge_identification _ _ c]
  exact (show Commute (c, (1 : Zc)) (1,Multiplicative.ofAdd (1:ℤ)) by
    change ((_,_) * (_,_) : C × Zc) = _; simp).map (right C.subtype (MonoidHom.inl C Zc))

end Extension

variable (C W : Subgroup U)
private abbrev H := Double C
private abbrev i₁ := left C.subtype C.subtype
private abbrev i₂ := right C.subtype C.subtype
private theorem inj₁ : Function.Injective (i₁ C) :=
  Monoid.PushoutI.of_injective (φ := edge C.subtype C.subtype)
    (fun i => by cases i <;> exact Subtype.val_injective) false
private theorem inj₂ : Function.Injective (i₂ C) :=
  Monoid.PushoutI.of_injective (φ := edge C.subtype C.subtype)
    (fun i => by cases i <;> exact Subtype.val_injective) true

private noncomputable abbrev w₁ := W.equivMapOfInjective (i₁ C) (inj₁ C)
private noncomputable abbrev w₂ := W.equivMapOfInjective (i₂ C) (inj₂ C)

/-- The second edge identifies the copy of W in the second vertex with its copy in the first. -/
noncomputable def gluing : W.map (i₂ C) ≃* W.map (i₁ C) := (w₂ C W).symm.trans (w₁ C W)

private theorem glue (w : W) : (gluing C W (w₂ C W w) : H C) = i₁ C w := by
  simp [gluing,w₁]

theorem gluing_right (w : W) :
    (gluing C W ⟨right C.subtype C.subtype w, ⟨w,w.property,rfl⟩⟩ : H C) =
      left C.subtype C.subtype w := glue C W w

/-- First form the double along C, then glue its two copies of W by an HNN letter. -/
abbrev Surface := HNNExtension (H C) _ _ (gluing C W)

/-- The ambient group centralizes C first, then the original copy of W. -/
abbrev Ambient := Extension (W.map (incl C))

private abbrev ℓ₁ : Ambient C W := incl (W.map (incl C)) (stable C)
private abbrev ℓ₂ : Ambient C W := stable (W.map (incl C))
private abbrev baseMap : H C →* Ambient C W :=
  (incl (W.map (incl C))).comp (DoubleEmbedding.embed C)

private theorem respects (x : W.map (i₂ C)) :
    (ℓ₂ C W * (ℓ₁ C W)⁻¹) * baseMap C W x = baseMap C W (gluing C W x) * (ℓ₂ C W * (ℓ₁ C W)⁻¹) := by
  obtain ⟨w,rfl⟩ := (w₂ C W).surjective x
  rw [glue]
  change _ * incl _ (DoubleEmbedding.embed C (i₂ C w)) =
    incl _ (DoubleEmbedding.embed C (i₁ C w)) * _
  rw [embed_right,embed_left,MulAut.conj_apply,map_mul,map_mul,map_inv]
  have hc : Commute (incl (W.map (incl C)) (incl C w)) (ℓ₂ C W) :=
    stable_commutes (W.map (incl C)) ⟨incl C w, ⟨w,w.property,rfl⟩⟩
  calc
    _ = ℓ₂ C W * incl _ (incl C w) * (ℓ₁ C W)⁻¹ := by dsimp [ℓ₁,ℓ₂]; group
    _ = _ := by rw [hc.symm.eq,mul_assoc]

/-- Both vertex maps agree with the even-stage inclusion and its first
longitude conjugate. The stable surface loop maps to the second longitude
times the inverse of the first longitude. -/
noncomputable def embed : Surface C W →* Ambient C W :=
  HNNExtension.lift (baseMap C W) (ℓ₂ C W * (ℓ₁ C W)⁻¹) (respects C W)

@[simp] theorem embed_base (g : H C) : embed C W (HNNExtension.of g) =
    incl (W.map (incl C)) (DoubleEmbedding.embed C g) := HNNExtension.lift_of ..

@[simp] theorem embed_stable : embed C W HNNExtension.t =
    stable (W.map (incl C)) * (incl (W.map (incl C)) (stable C))⁻¹ := HNNExtension.lift_t ..

private abbrev D := Surface C W
private abbrev sheet := D C W ⊕ D C W
private abbrev τ : D C W := HNNExtension.t
private abbrev lhs : U →* D C W := HNNExtension.of.comp (i₁ C)
private abbrev rhs : U →* D C W := HNNExtension.of.comp (i₂ C)

private theorem boundary (w : W) : τ C W * rhs C W w = lhs C W w * τ C W := by
  have h := HNNExtension.t_mul_of (φ := gluing C W) (w₂ C W w)
  rw [glue] at h
  exact h

private def twist {A : Type*} [Group A] (t : A) : Equiv.Perm (A ⊕ A) where
  toFun := Sum.elim (fun x => .inr (t⁻¹*x)) (fun x => .inl (t*x))
  invFun := Sum.elim (fun x => .inr (t⁻¹*x)) (fun x => .inl (t*x))
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private noncomputable def vertexAction : U →* Equiv.Perm (sheet C W) where
  toFun u := Equiv.sumCongr (Equiv.mulLeft (lhs C W u)) (Equiv.mulLeft (rhs C W u))
  map_one' := by ext (x | x) <;> simp
  map_mul' a b := by ext (x | x) <;> simp [mul_assoc]

private abbrev swap : Equiv.Perm (sheet C W) := Equiv.sumComm _ _

private theorem swapCommutes (c : C) : Commute (vertexAction C W c) (swap C W) := by
  have h : lhs C W c = rhs C W c := congrArg HNNExtension.of (edge_identification _ _ c)
  apply Equiv.ext
  rintro (x|x)
  all_goals first | exact congrArg Sum.inr (congrArg (· * x) h.symm)
                    | exact congrArg Sum.inl (congrArg (· * x) h)

private noncomputable def firstAction := extend C (vertexAction C W) (swap C W) (swapCommutes C W)

private theorem twistCommutes (w : W.map (incl C)) :
    Commute (firstAction C W w) (twist (τ C W)) := by
  obtain ⟨z,hz,he⟩ := w.property
  rw [← he]
  change Commute (extend C _ _ _ (incl C z)) _
  rw [extend_incl]
  have h := boundary C W ⟨z,hz⟩
  apply Equiv.ext
  rintro (x|x)
  · change Sum.inr (rhs C W z * ((τ C W)⁻¹*x)) = (Sum.inr ((τ C W)⁻¹*(lhs C W z*x)) : sheet C W)
    apply congrArg Sum.inr
    have rel : rhs C W z * (τ C W)⁻¹ = (τ C W)⁻¹ * lhs C W z := by
      have e := congrArg (fun a => (τ C W)⁻¹ * a * (τ C W)⁻¹) h
      simpa [mul_assoc] using e
    simpa [mul_assoc] using congrArg (· * x) rel
  · change Sum.inl (lhs C W z * (τ C W*x)) = (Sum.inl (τ C W*(rhs C W z*x)) : sheet C W)
    exact congrArg Sum.inl (by simpa [mul_assoc] using congrArg (· * x) h.symm)

private noncomputable def action : Ambient C W →* Equiv.Perm (sheet C W) :=
  extend _ (firstAction C W) (twist (τ C W)) (twistCommutes C W)

private abbrev observes := (action C W).comp (embed C W)

private theorem action_first (x : U) : action C W (incl _ (incl C x)) = vertexAction C W x := by
  rw [action,extend_incl,firstAction,extend_incl]

private theorem action_l₁ : action C W (ℓ₁ C W) = swap C W := by
  rw [action,ℓ₁,extend_incl,firstAction,extend_stable]

private theorem action_l₂ : action C W (ℓ₂ C W) = twist (τ C W) := by
  rw [action,ℓ₂,extend_stable]

private def Observed (g : D C W) : Prop :=
  ∀ y : D C W, observes C W g (.inl y) = .inl (g*y)

private theorem observed_mul {x y : D C W} (hx : Observed C W x) (hy : Observed C W y) :
    Observed C W (x*y) := by
  intro z
  rw [map_mul,Equiv.Perm.mul_apply,hy,hx,mul_assoc]

private theorem observed_inverse {x : D C W} (hx : Observed C W x) : Observed C W x⁻¹ := by
  intro z
  change observes C W x⁻¹ _ = _
  rw [map_inv]
  change (observes C W x).symm _ = _
  apply (Equiv.symm_apply_eq _).mpr
  rw [hx,mul_inv_cancel_left]

private theorem observed_left (x : U) : Observed C W (lhs C W x) := by
  intro y
  change action C W (embed C W (HNNExtension.of (i₁ C x))) _ = _
  rw [embed_base,embed_left,action_first]
  rfl

private theorem observed_right (x : U) : Observed C W (rhs C W x) := by
  intro y
  change action C W (embed C W (HNNExtension.of (i₂ C x))) _ = _
  rw [embed_base,embed_right,MulAut.conj_apply,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
    action_first,action_l₁]
  rfl

private theorem observed_base (x : H C) : Observed C W (HNNExtension.of x) := by
  induction x using Monoid.PushoutI.induction_on with
  | of i x => cases i
              · exact observed_left C W x
              · exact observed_right C W x
  | base c =>
    rw [← Monoid.PushoutI.of_apply_eq_base _ false]
    exact observed_left C W c
  | mul x y hx hy => rw [map_mul]; exact observed_mul C W hx hy

private theorem observed_stable : Observed C W (τ C W) := by
  intro y
  change action C W (embed C W HNNExtension.t) _ = _
  rw [embed_stable,map_mul,map_inv,action_l₁,action_l₂]
  rfl

/-- Proposition 5.5, after identifying the odd surface group with its two-edge
graph of groups. The two-sheet action restricts to left multiplication on
the surface group. This works for arbitrary subgroups C and W of U. -/
theorem embed_injective : Function.Injective (embed C W) := by
  have all (x : D C W) : Observed C W x := by
    induction x using HNNExtension.induction_on with
    | of x => exact observed_base C W x
    | t => exact observed_stable C W
    | mul _ _ hx hy => exact observed_mul C W hx hy
    | inv x hx => exact observed_inverse C W hx
  intro x y h
  have e := congrArg (fun a => action C W a (.inl 1)) h
  change observes C W x (.inl 1) = observes C W y (.inl 1) at e
  rw [all x 1,all y 1] at e
  simpa using Sum.inl.inj e

/-- The two embedded copies of the cut-surface group in the ambient presentation. -/
abbrev firstVertex : U →* Ambient C W := (incl (W.map (incl C))).comp (incl C)

abbrev secondVertex : U →* Ambient C W :=
  (MulAut.conj (ℓ₁ C W)).toMonoidHom.comp (firstVertex C W)

@[simp] theorem embed_firstVertex (u : U) :
    embed C W (HNNExtension.of (left C.subtype C.subtype u)) = firstVertex C W u := by
  rw [embed_base,embed_left]; rfl

@[simp] theorem embed_secondVertex (u : U) :
    embed C W (HNNExtension.of (right C.subtype C.subtype u)) = secondVertex C W u := by
  rw [embed_base,embed_right,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rfl

/-- The image described immediately after v2 Proposition 5.5 is the
subgroup generated by the first and second vertices and the based stable loop. -/
theorem range_embed : (embed C W).range =
    ((firstVertex C W).range ⊔ (secondVertex C W).range) ⊔
      Subgroup.zpowers (ℓ₂ C W * (ℓ₁ C W)⁻¹) := by
  let N := ((firstVertex C W).range ⊔ (secondVertex C W).range) ⊔
      Subgroup.zpowers (ℓ₂ C W * (ℓ₁ C W)⁻¹)
  have h₁ : (firstVertex C W).range ≤ N := le_sup_left.trans le_sup_left
  have h₂ : (secondVertex C W).range ≤ N := le_sup_right.trans le_sup_left
  have h₃ : Subgroup.zpowers (ℓ₂ C W * (ℓ₁ C W)⁻¹) ≤ N := le_sup_right
  have left_mem (u : U) : embed C W (lhs C W u) ∈ N :=
    h₁ ⟨u,(embed_firstVertex C W u).symm⟩
  have right_mem (u : U) : embed C W (rhs C W u) ∈ N :=
    h₂ ⟨u,(embed_secondVertex C W u).symm⟩
  have base_mem (g : H C) : embed C W (HNNExtension.of g) ∈ N := by
    induction g using Monoid.PushoutI.induction_on with
    | of i z => cases i
                · exact left_mem z
                · exact right_mem z
    | base c => rw [← Monoid.PushoutI.of_apply_eq_base _ false]; exact left_mem c
    | mul x y hx hy => rw [map_mul,map_mul]; exact N.mul_mem hx hy
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using HNNExtension.induction_on with
    | of x => exact base_mem x
    | t => rw [embed_stable]; exact h₃ (Subgroup.mem_zpowers _)
    | mul x y hx hy => rw [map_mul]; exact N.mul_mem hx hy
    | inv x hx => rw [map_inv]; exact N.inv_mem hx
  · refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨u,rfl⟩; exact ⟨lhs C W u,embed_firstVertex C W u⟩
    · rintro _ ⟨u,rfl⟩; exact ⟨rhs C W u,embed_secondVertex C W u⟩
    · exact Subgroup.zpowers_le.mpr ⟨τ C W,embed_stable C W⟩

#print axioms range_embed
#print axioms embed
#print axioms embed_stable
#print axioms embed_injective
end EmbeddedSurfaces.OddDouble
