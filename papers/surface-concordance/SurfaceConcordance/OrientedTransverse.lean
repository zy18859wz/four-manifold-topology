import SurfaceConcordance.OrientedHeight
import SurfaceConcordance.JetCharts

/-! The chart smoothness used in the signed calculation is automatic.
The smooth immersion supplies smoothness of the whole raised map. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology Raised Jet
open scoped Manifold ContDiff

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    {f g : C(S,X)} (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (base : S) {x : X} (accessPath : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)
    (h : C(S × I,ℝ)) (s : Raised.Small h)

include fi gi in
theorem difference_smooth_of_immersion
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (q : OrderedDouble A.map) :
    ContDiffAt ℝ ∞ (differenceAt o w A.map h q) (pairCoordinates o A.map q q) := by
  have sheet (p : S × I) (ht : 0 < p.2 ∧ p.2 < 1) :
      ContDiffAt ℝ ∞ (fun u => raisedCoord w A.map h (A.map p).1 (sourcePoint o p u))
        (sourceCoord o p) := by
    have localMap := (imm.contMDiff p).comp_of_eq (smooth_source o p ht) (sourcePoint_coord o p)
    exact ((smooth_target w (Raised.map A.map h p)).comp_of_eq localMap
      (congrArg (Raised.map A.map h) (sourcePoint_coord o p))).contDiffAt
  have left := sheet q.val.1 (double_times A fi gi q.property.1 q.property.2)
  have right := sheet q.val.2 (double_times A fi gi q.property.1.symm q.property.2.symm)
  rw [← q.property.2] at right
  exact (left.comp (pairCoordinates o A.map q q) contDiffAt_fst).sub
    (right.comp (pairCoordinates o A.map q q) contDiffAt_snd)

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [SecondCountableTopology S] [SecondCountableTopology X]
    [T2Space S] [T2Space X] [CompactSpace S] [ConnectedSpace X] [ConnectedSpace S]

/-- Proposition 3.2 in oriented chart coordinates. Only immersivity and
transversality of the actual small raise are needed beyond genericity of A.
The proof works for tracks with arbitrary interior clock. -/
theorem height_of_transverse
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base accessPath h s =
        SignedTarget.iota _ (q A base accessPath fi gi reg) :=
  height_preferred o w A base accessPath fi gi reg h s imm transverse
    (fun q _ => (difference_smooth_of_immersion o w A fi gi h imm q).of_le (by simp))

end SurfaceConcordance.Geometric
