import SurfaceConcordance.RaisedPreferred
import SurfaceConcordance.RaisedJacobian
import SurfaceConcordance.IndexTwo

/-! Section 3 in the actual surface-image subgroup and its integral
target. The only inputs about the height and ordered locus below are
local differential data and an oriented traversal for the paired terms. -/
noncomputable section
namespace SurfaceConcordance
theorem SubgroupCover.index_eq {X : Type*} [TopologicalSpace X] {x : X}
    {H : Subgroup (FundamentalGroup X x)} (C : SubgroupCover x H) :
    (pointedSubgroup C.projection C.point).index = H.index := by
  rcases C with @⟨E,top,pc,p,hp,w,hw,im⟩
  subst x
  have e : FundamentalGroup.mapOfEq p (rfl : p w = p w) = FundamentalGroup.map p w := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [e] at im
  exact congrArg Subgroup.index im

namespace Geometric
open Set Topology Raised CircleCount
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] [ConnectedSpace X] [ConnectedSpace S] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (base : S) {x : X} (accessPath : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)
    (h : C(S × I,ℝ)) (s : Raised.Small h)

/-- Conditional form of Proposition 3.2. No chosen orderings, paths,
signed counts, parity calculations or cancellation identities are premises. -/
theorem height_preferred_of_adapted
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q))
    (adapt : ∀ K : ConnectedComponents (UnorderedDouble A.map),
      (∃ u : UnorderedDouble (Raised.map A.map h), (unordered A.map h u).val ∈ componentSet K) →
      (∀ q ∈ orderedOver K, reverseLabel _ (preferredSpatialLabel A base accessPath q) ≠
        preferredSpatialLabel A base accessPath q) →
      AdaptedCircuit o w A.map h K) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base accessPath h s = SignedTarget.iota _ (q A base accessPath fi gi reg) :=
  height_preferred_in_charts o w A base accessPath fi gi reg h s imm transverse smooth
    (fun q z => invertible_of_volume o w A.map h q z (smooth q z) transverse) adapt

/-- Index two leaves no paired terms. The adapted-circuit premise disappears. -/
theorem height_preferred_index_two
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q))
    (idx : (surfaceImage f base accessPath).index = 2) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base accessPath h s = SignedTarget.iota _ (q A base accessPath fi gi reg) := by
  apply height_preferred_of_adapted o w A base accessPath fi gi reg h s imm transverse smooth
  rintro K ⟨u,hu⟩ mixed
  obtain ⟨q,eq⟩ := Quotient.exists_rep (unordered A.map h u).val
  have i := (coverFor base accessPath).index_eq.trans idx
  exact (mixed q (show forgetOrder q ∈ componentSet K by rw [show forgetOrder q = _ from eq];exact hu)
    (IndexTwo.selfDual i _)).elim

theorem height_vanishing_of_adapted
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q))
    (adapt : ∀ K : ConnectedComponents (UnorderedDouble A.map),
      (∃ u : UnorderedDouble (Raised.map A.map h), (unordered A.map h u).val ∈ componentSet K) →
      (∀ q ∈ orderedOver K, reverseLabel _ (preferredSpatialLabel A base accessPath q) ≠
        preferredSpatialLabel A base accessPath q) →
      AdaptedCircuit o w A.map h K) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base accessPath h s = 0 ↔ q A base accessPath fi gi reg = 0 := by
  obtain ⟨fin,he⟩ := height_preferred_of_adapted o w A base accessPath fi gi reg h s imm transverse smooth adapt
  refine ⟨fin,?_⟩
  rw [he]
  exact map_eq_zero_iff _ (SignedTarget.iota_injective _)
end Geometric
end SurfaceConcordance
