module

public import Formal.Tube

@[expose] public section
noncomputable section

open Set Topology
open scoped Classical

namespace Niu

/-- A parameterized embedded closed tube with open tube interior. -/
structure Patch {M : Type} [TopologicalSpace M] (e : V → M) : Prop where
  emb : IsEmbedding e
  interior_open : IsOpen (e '' {v : V | ‖v.2.val‖ < 1})

namespace Patch

variable {M : Type} [TopologicalSpace M] {e : V → M} (a : Patch e)

def extend (e : V → M) (f : ↥Rel) (x : M) : M :=
  if x ∈ range e then e (f.val (Function.invFun e x)) else x

include a in
theorem extend_on (f : ↥Rel) (v : V) : extend e f (e v) = e (f.val v) := by
  rw [extend, ite_eq_left (mem_range_self v),Function.leftInverse_invFun a.emb.injective]

omit [TopologicalSpace M] in
theorem extend_off (f : ↥Rel) {x : M} (hx : x ∉ range e) : extend e f x = x := by
  rw [extend, ite_eq_right hx]

include a in
theorem extend_border (f : ↥Rel) {x : M} (hx : x ∉ e '' {v : V | ‖v.2.val‖ < 1}) :
    extend e f x = x := by
  by_cases h : x ∈ range e
  · obtain ⟨v,rfl⟩ := h
    have hv : 1 ≤ ‖v.2.val‖ := le_of_not_gt (fun h' => hx ⟨v,h',rfl⟩)
    rw [a.extend_on,rel_boundary f v ((disk_le _).antisymm hv)]
  · exact extend_off f h

include a in
theorem extend_left (f : ↥Rel) : Function.LeftInverse (extend e f⁻¹) (extend e f) := by
  intro x
  by_cases h : x ∈ range e
  · obtain ⟨v,rfl⟩ := h
    rw [a.extend_on,a.extend_on]
    exact congrArg e (f.val.symm_apply_apply v)
  · rw [extend_off _ h,extend_off _ h]

variable [T2Space M]

include a in
theorem closed : IsClosed (range e) := (isCompact_range a.emb.continuous).isClosed

include a in
theorem extend_joint {X : Type*} [TopologicalSpace X] (f : X → ↥Rel)
    (hc : Continuous (fun z : X × V => (f z.1).val z.2)) :
    Continuous (fun z : X × M => extend e (f z.1) z.2) := by
  let F := fun z : X × M => extend e (f z.1) z.2
  let S : Set (X × M) := Prod.snd ⁻¹' range e
  let T : Set (X × M) := Prod.snd ⁻¹' (e '' {v : V | ‖v.2.val‖ < 1})ᶜ
  have hs : IsClosed S := a.closed.preimage continuous_snd
  have ht : IsClosed T := a.interior_open.isClosed_compl.preimage continuous_snd
  have hu : S ∪ T = univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases h : z.2 ∈ range e
    · exact Or.inl h
    · exact Or.inr (fun ⟨v,_,hv⟩ => h ⟨v,hv⟩)
  have hInv : ContinuousOn (fun z : X × M => Function.invFun e z.2) S := by
    rw [a.emb.continuousOn_iff]
    exact continuous_snd.continuousOn.congr fun _ h => Function.invFun_eq h
  have hS : ContinuousOn F S := by
    apply (a.emb.continuous.comp_continuousOn
      (hc.comp_continuousOn (continuous_fst.continuousOn.prodMk hInv))).congr
    intro z hz
    exact ite_eq_left hz
  have hT : ContinuousOn F T :=
    continuous_snd.continuousOn.congr (fun z hz => a.extend_border (f z.1) hz)
  exact continuousOn_univ.mp (hu ▸ hS.union_of_isClosed hT hs ht : ContinuousOn F univ)

include a in
theorem extend_continuous (f : ↥Rel) : Continuous (extend e f) := by
  have hc := a.extend_joint (fun _ : unitInterval => f) (RelJoint.const f).1
  exact hc.comp (show Continuous (fun x : M => ((0 : unitInterval),x)) from
    continuous_const.prodMk continuous_id)

/-- Extend a relative homeomorphism by the identity. -/
def implant (a : Patch e) : ↥Rel →* (M ≃ₜ M) where
  toFun f := {
    toFun := extend e f
    invFun := extend e f⁻¹
    left_inv := a.extend_left f
    right_inv := by intro x; simpa only [inv_inv] using a.extend_left f⁻¹ x
    continuous_toFun := a.extend_continuous f
    continuous_invFun := a.extend_continuous f⁻¹ }
  map_one' := by
    apply Homeomorph.ext
    intro x
    change extend e 1 x = x
    by_cases h : x ∈ range e
    · obtain ⟨v,rfl⟩ := h
      exact a.extend_on _ _
    · exact extend_off _ h
  map_mul' f g := by
    apply Homeomorph.ext
    intro x
    change extend e (f*g) x = extend e f (extend e g x)
    by_cases h : x ∈ range e
    · obtain ⟨v,rfl⟩ := h
      rw [a.extend_on,a.extend_on,a.extend_on]
      rfl
    · rw [extend_off _ h,extend_off _ h,extend_off _ h]

theorem implant_on (f : ↥Rel) (v : V) : a.implant f (e v) = e (f.val v) :=
  a.extend_on f v

theorem implant_off (f : ↥Rel) {x : M} (hx : x ∉ range e) : a.implant f x = x :=
  extend_off f hx

theorem implant_joint (h : unitInterval → ↥Rel) (hh : RelJoint h) :
    Continuous (fun z : unitInterval × M => a.implant (h z.1) z.2) ∧
    Continuous (fun z : unitInterval × M => (a.implant (h z.1)).symm z.2) :=
  ⟨a.extend_joint h hh.1,a.extend_joint (fun t => (h t)⁻¹) hh.2⟩

end Patch

end Niu
