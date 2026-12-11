import SurfaceConcordance.RaisedAssemble
import SurfaceConcordance.HeightPaired
import SurfaceConcordance.RaisedFinite
import SurfaceConcordance.RaisedInverse

/-! Section 3. The height identity relative to explicit local differential
hypotheses and an adapted oriented circuit on each relevant paired component.
Neither cancellation nor any signed or unsigned count is a hypothesis. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology Raised CircleCount
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [PathConnectedSpace E]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) (h : C(S × I,ℝ)) (s : Raised.Small h)

include s in
theorem height_identity_of_adapted [Finite (UnorderedDouble (Raised.map A.map h))]
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (simple : ∀ q, delta A.map h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A.map h) U)
    (adapt : ∀ K : ConnectedComponents (UnorderedDouble A.map),
      (∃ u : UnorderedDouble (Raised.map A.map h), (unordered A.map h u).val ∈ componentSet K) →
      (∀ q ∈ orderedOver K,
        let D := SpatialCount.mapLabel p v A.map (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) q
        reverseLabel _ D ≠ D) →
      AdaptedCircuit o w A.map h K) :
    signedPointSum o w A.map h p v (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) =
    SignedTarget.iota _ (qLift A p v hp F hf fi gi reg) := by
  letI := chart_locallyPathConnected (M:=X) (𝓡 4)
  let L := A.liftFrom p hp F hf
  let hL := A.liftFrom_projects p hp F hf
  have lc := SpatialCount.locallyConstant p v A.map L hL hp
  rw [height_split o w A p v hp F hf fi gi reg h s transverse simple]
  refine (congrArg (_ + ·) (remainder_zero_of_components o w A.map h p v L hL lc ?_)).trans (add_zero _)
  intro K meet mixed inst
  exact paired_cancel o w A.map h p v L hL K lc mixed (adapt K meet mixed)

include s in
/-- In the absence of any non-self-dual labels, the signed identity uses
no oriented-circuit input. This also applies when the subgroup has index two. -/
theorem height_identity_all_selfDual [Finite (UnorderedDouble (Raised.map A.map h))]
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (simple : ∀ q, delta A.map h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A.map h) U)
    (sd : ∀ D : Label (pointedSubgroup p v), reverseLabel _ D = D) :
    signedPointSum o w A.map h p v (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) =
    SignedTarget.iota _ (qLift A p v hp F hf fi gi reg) := by
  apply height_identity_of_adapted o w A p v hp F hf fi gi reg h s transverse simple
  rintro K ⟨u,hu⟩ mixed
  obtain ⟨q,eq⟩ := Quotient.exists_rep (unordered A.map h u).val
  exact (mixed q (show forgetOrder q ∈ componentSet K by rw [show forgetOrder q = _ from eq];exact hu)
    (sd _)).elim
end SurfaceConcordance.Geometric
