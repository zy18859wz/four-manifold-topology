import SurfaceConcordance.SevenAllSums
import SurfaceConcordance.SevenLiftsAll
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic GraphBuild.Stabilize Exterior Sum.Glue Band.Family
open Sum.Glue.Six (Bit productBit)
open scoped ContDiff Manifold Classical
set_option maxHeartbeats 3600000
set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold sphereAtlas sphereManifold
attribute [local instance] productAtlas productManifold

namespace GraphBuild.Stabilize
open CircleCount
open scoped symmDiff
variable {S W : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

theorem Persists.in_place {F : Finset ℕ+ → C(S,W)}
    (h : Persists F) (o : OrientedAtlas 4 W) (L J : Finset ℕ+) :
    PairResult L J (F L) (F J) := by
  exact h L J 0 (fun _ => W) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) W o (F L) (F J) .refl

/-- Both families are constant on an open neighbourhood of one smooth
closed disk, for all indices and for all the displayed homotopies. -/
def CommonDisk (v : S) {X : Type} [TopologicalSpace X] (f : C(S,N)) (i : N × Ang → X)
    (F : Finset ℕ+ → C(S,N × Ang)) (H : Finset ℕ+ → C(S,X))
    (A : ∀ L J, Track (F L) (F J)) (T : ∀ L J, Track (H L) (H J)) : Prop :=
  ∃ (q : C(UnitDisk 2,S)) (R : Set S), IsClosedEmbedding q ∧ DiskSmooth (𝓡 2) q ∧
    q (origin 2) = v ∧ IsOpen R ∧ range q ⊆ R ∧
    (∀ L x, x ∈ R → F L x = (f x,0) ∧ H L x = i (f x,0)) ∧
    ∀ L J x, x ∈ R → ∀ u, (A L J).map (x,u) = ((f x,0),u) ∧
      (T L J).map (x,u) = (i (f x,0),u)

end GraphBuild.Stabilize
end SurfaceConcordance

