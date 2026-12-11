import SurfaceConcordance.SpatialCount
import SurfaceConcordance.ProjectedVanishing

/-! For a collared track the time component may vary along with its spatial
lift under approximation. The group still labels coincidences in space. -/
noncomputable section
namespace SurfaceConcordance.SpatialCount
open Filter Set
open scoped Topology
variable {P E X : Type*} [TopologicalSpace P] [CompactSpace P] [LocallyCompactSpace P]
  [TopologicalSpace E] [TopologicalSpace X] [T2Space X]

def spacetime (p : C(E,X)) (B : C(P,E × I)) : C(P,X × I) :=
  ⟨fun z => (p (B z).1,(B z).2), (p.continuous.comp (continuous_fst.comp B.continuous)).prodMk
    (continuous_snd.comp B.continuous)⟩

def spaceLift (B : C(P,E × I)) : C(P,E) := ⟨fun z => (B z).1, continuous_fst.comp B.continuous⟩

variable (p : C(E,X)) (hc : IsCoveringMap (p : E → X))
include hc in
theorem eventually_separates_spacetime (L : C(P,E × I)) (h : C(P,ℝ))
    (hi : Function.Injective fun z => (spacetime p L z,h z)) :
    ∀ᶠ B in 𝓝 L, ∀ x y, spacetime p B x = spacetime p B y →
      spaceLift B x ≠ spaceLift B y → h x ≠ h y := by
  let T := C(P,E × I) × (P × P)
  let f (z : T) := z.1 z.2.1
  let g (z : T) := z.1 z.2.2
  have hf : Continuous f := continuous_eval.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg : Continuous g := continuous_eval.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  let bad := distinctLiftCoincidences p (Prod.fst ∘ f) (Prod.fst ∘ g) ∩
    {a : T | (f a).2 = (g a).2} ∩ {a : T | h a.2.1 = h a.2.2}
  have hb : IsClosed bad := ((isClosed_distinctLiftCoincidences hc (continuous_fst.comp hf)
    (continuous_fst.comp hg)).inter (isClosed_eq (continuous_snd.comp hf) (continuous_snd.comp hg))).inter
      (isClosed_eq (h.continuous.comp (continuous_fst.comp continuous_snd))
        (h.continuous.comp (continuous_snd.comp continuous_snd)))
  have hL : L ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨B,x,y⟩,⟨⟨⟨eq,ne⟩,clock⟩,hh⟩,hB⟩
    change B = L at hB
    subst B
    exact ne (congrArg (fun z => (L z).1) (hi (Prod.ext (Prod.ext eq clock) hh)))
  filter_upwards [(isClosedMap_fst_of_compactSpace bad hb).isOpen_compl.mem_nhds hL] with B hB
  intro x y eq ne hh
  exact hB ⟨(B,x,y),⟨⟨⟨congrArg Prod.fst eq, ne⟩,congrArg (fun v : X × I => v.2) eq⟩,hh⟩,rfl⟩

variable [PathConnectedSpace E] (b : E)

theorem eventually_qGeneric_zero_real (L : C(P,E × I)) (h : C(P,ℝ))
    (hi : Function.Injective fun z => (spacetime p L z,h z)) :
    ∀ᶠ B in 𝓝 L, ∀ _hl : LocallyConnectedSpace (Different (spacetime p B) (spaceLift B)),
      qGeneric p b (spacetime p B) (spaceLift B) (fun _ => rfl) hc = 0 := by
  filter_upwards [eventually_separates_spacetime p hc L h hi] with B hB
  intro hl
  let A := spacetime p B
  let L' := spaceLift B
  let e : ∀ z, p (L' z) = (A z).1 := fun _ => rfl
  letI := finite_crossed p b A L' e hc
  haveI : IsEmpty (CircleCount.Crossed A (pointedSubgroup p b) (mapLabel p b A L' e)) := by
    constructor
    intro k
    obtain ⟨z,hz⟩ := k.property.2.1.nonempty
    obtain ⟨q,hq,he⟩ := height_collision_of_swap_mem h h.continuous k.property.2.1.isPreconnected
      hz (CircleCount.swap_mem_orderedOver hz)
    have hne : L' q.val.1 ≠ L' q.val.2 := by
      intro eq
      have hid := (fiberPairLabel_identity_iff p b hc (spatialEq p A L' e q)).mpr eq
      exact k.val.2.property.2 ((k.property.2.2 q hq).symm.trans hid)
    exact hB _ _ q.property.2 hne he
  classical
  change qGeneric p b A L' e hc = 0
  simp [qGeneric, CircleCount.genericVector]

theorem eventually_qGeneric_zero_embedded (L : C(P,E × I)) (hi : Function.Injective (spacetime p L)) :
    ∀ᶠ B in 𝓝 L, ∀ _hl : LocallyConnectedSpace (Different (spacetime p B) (spaceLift B)),
      qGeneric p b (spacetime p B) (spaceLift B) (fun _ => rfl) hc = 0 :=
  eventually_qGeneric_zero_real p hc b L (ContinuousMap.const P 0) fun _ _ eq => hi (congrArg Prod.fst eq)

theorem eventually_qGeneric_zero_circle {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (L : C(I × S,E × I)) (u : C(I × S,AddCircle (1:ℝ))) (bottom : ∀ z, u (0,z) = 0)
    (hi : Function.Injective fun z => (spacetime p L z,u z)) :
    ∀ᶠ B in 𝓝 L, ∀ _hl : LocallyConnectedSpace (Different (spacetime p B) (spaceLift B)),
      qGeneric p b (spacetime p B) (spaceLift B) (fun _ => rfl) hc = 0 := by
  obtain ⟨h,hh,_,_⟩ := exists_real_height_rel u ∅ bottom (by simp)
  apply eventually_qGeneric_zero_real p hc b L h
  intro x y he
  apply hi
  exact Prod.ext (congrArg (fun v : (X × I) × ℝ => v.1) he) ((hh x).symm.trans
    ((congrArg (fun t : ℝ => (t : AddCircle (1:ℝ))) (congrArg Prod.snd he)).trans (hh y)))

end SurfaceConcordance.SpatialCount
