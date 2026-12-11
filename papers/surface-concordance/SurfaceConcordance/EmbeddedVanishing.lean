import SurfaceConcordance.LiftedCount
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Maps.Proper.Basic

/-! Compact-open stability of distinct-lift separation, the approximation
argument used for continuous embedded tracks. Only the lift is varied.
No differentiability or local flatness of the original injection is needed. -/
noncomputable section
namespace SurfaceConcordance
open Set Filter
open scoped Topology
variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  [CompactSpace P] [LocallyCompactSpace P] [T2Space X]
variable (p : C(E,X)) (hc : IsCoveringMap (p : E → X))
include hc

/-- In a neighbourhood of an injective height extension, all projected
coincidences at *different lifted points* have different heights. -/
theorem eventually_separates_distinct_lifts (L : C(P,E)) (h : C(P,ℝ))
    (hinj : Function.Injective (fun x => (p (L x), h x))) :
    ∀ᶠ B in 𝓝 L, ∀ x y, p (B x) = p (B y) → B x ≠ B y → h x ≠ h y := by
  let T := C(P,E) × (P × P)
  let f (a : T) := a.1 a.2.1
  let g (a : T) := a.1 a.2.2
  have hf : Continuous f := continuous_eval.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg : Continuous g := continuous_eval.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  let bad := distinctLiftCoincidences p f g ∩ {a : T | h a.2.1 = h a.2.2}
  have hbad : IsClosed bad := (isClosed_distinctLiftCoincidences hc hf hg).inter
    (isClosed_eq (h.continuous.comp (continuous_fst.comp continuous_snd))
      (h.continuous.comp (continuous_snd.comp continuous_snd)))
  have ho := (isClosedMap_fst_of_compactSpace bad hbad).isOpen_compl
  have hL : L ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨B,x,y⟩, ⟨⟨he,hn⟩,hh⟩,hB⟩
    change B = L at hB
    subst B
    exact hn (congrArg L (hinj (Prod.ext he hh)))
  filter_upwards [ho.mem_nhds hL] with B hB
  exact fun x y he hn hh => hB ⟨(B,x,y), ⟨⟨he,hn⟩,hh⟩,rfl⟩

theorem eventually_no_distinct_lifts (L : C(P,E)) (hi : Function.Injective (p ∘ L)) :
    ∀ᶠ B in 𝓝 L, ∀ x y, p (B x) = p (B y) → B x = B y := by
  have hs := eventually_separates_distinct_lifts p hc L (ContinuousMap.const P (0:ℝ))
    (fun _ _ e => hi (congrArg Prod.fst e))
  filter_upwards [hs] with B hB
  intro x y e
  by_contra ne
  exact hB x y e ne rfl

variable [PathConnectedSpace E] (b : E)

/-- Every sufficiently close lift gives zero for the actual component count
whenever that count is defined by local connectedness. Covers both an
embedded projection (use constant height) and an embedded real-height lift. -/
theorem eventually_qGeneric_zero (L : C(P,E)) (h : C(P,ℝ))
    (hi : Function.Injective fun x => (p (L x),h x)) :
    ∀ᶠ B in 𝓝 L, ∀ _hl : LocallyConnectedSpace (LiftedCount.Different p B),
      LiftedCount.qGeneric p b B hc = 0 := by
  filter_upwards [eventually_separates_distinct_lifts p hc L h hi] with B hB
  intro hl
  letI := LiftedCount.finite_crossed p b B hc
  haveI : IsEmpty (CircleCount.Crossed (p ∘ B) _ (LiftedCount.mapLabel p b B)) := by
    constructor
    intro k
    obtain ⟨z,hz⟩ := k.property.2.1.nonempty
    obtain ⟨q,hq,he⟩ := height_collision_of_swap_mem h h.continuous k.property.2.1.isPreconnected
      hz (CircleCount.swap_mem_orderedOver hz)
    have hne : B q.val.1 ≠ B q.val.2 := by
      intro eq
      have hid := (fiberPairLabel_identity_iff p b hc q.property.2).mpr eq
      exact k.val.2.property.2 ((k.property.2.2 q hq).symm.trans hid)
    exact hB _ _ q.property.2 hne he
  classical
  simp [LiftedCount.qGeneric, CircleCount.genericVector]

end SurfaceConcordance
