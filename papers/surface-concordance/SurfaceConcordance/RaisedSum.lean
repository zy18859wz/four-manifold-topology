import SurfaceConcordance.RaisedWinding
import SurfaceConcordance.RaisedSigns
import SurfaceConcordance.RaisedVisible

/-! The signed sum on the actual unordered double points of A_h. The
self-dual terms are evaluated by the geometric height parity theorem.
All non-self-dual terms are explicitly retained as the remainder. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Set Topology Geometric SignedTarget
open scoped Manifold ContDiff Classical
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [PathConnectedSpace E]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I))
    (h : C(S × I,ℝ)) (s : Small h)
    (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (A z).1)

theorem sign_unit (q : OrderedDouble (map A h))
    (reg : HeightSigns.frameVolume (doubleMatrix o w A h q) ≠ 0) :
    intersectionSign o w A h q = 1 ∨ intersectionSign o w A h q = -1 := by
  rcases reg.lt_or_gt with he|he
  · exact Or.inr (by rw [intersectionSign,integerSign,ite_eq_right (not_lt.mpr he.le),ite_eq_left he])
  · exact Or.inl (by rw [intersectionSign,integerSign,ite_eq_left he])

def fromCircle (q : OrderedDouble (circleMap A h)) : OrderedDouble (map A h) :=
  (ordered A h).symm (orderedCircle A h s q)

theorem fromCircle_circuit [T2Space S] (q : OrderedDouble (circleMap A h)) :
    circleEquiv A h s (forgetOrder (fromCircle A h s q)) = forgetOrder q := by
  apply (unorderedCircle A h s).injective
  rw [circleEquiv_projection]
  apply Subtype.ext
  change forgetOrder (ordered A h (fromCircle A h s q)).val = forgetOrder (orderedCircle A h s q).val
  rw [fromCircle,Homeomorph.apply_symm_apply]

/-- The summand agrees with the signed term computed with arbitrary
paths upstairs in the product covering, with its actual winding number. -/
theorem signedPoint_eq_paths (q : OrderedDouble (circleMap A h))
    (a : Path (v,(0:ℝ)) (productLift h L q.val.1))
    (b : Path (v,(0:ℝ)) (productLift h L q.val.2)) :
    signedPoint o w A h p v L hL (forgetOrder (fromCircle A h s q)) =
    intersectionSign o w A h (fromCircle A h s q) • basisClass _ (pathIndex A h p v L hL q a b) := by
  rw [pathIndex_eq A h s]
  change _ • basisClass _ (SpatialCount.mapLabel p v A L hL
    (ordered A h (fromCircle A h s q)).val, (0:ℤ)) = _
  rw [fromCircle,Homeomorph.apply_symm_apply]

variable [T2Space S]

def pairedTerm (u : UnorderedDouble (map A h)) : Target (pointedSubgroup p v) :=
  if selfDualAt A (SpatialCount.mapLabel p v A L hL) (unordered A h u).val
  then 0 else signedPoint o w A h p v L hL u

theorem split_point (reg : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A h q) ≠ 0)
    (u : UnorderedDouble (map A h)) :
    signedPoint o w A h p v L hL u =
    iota _ (visibleAt A (SpatialCount.mapLabel p v A L hL)
      (fun q => fiberPairLabel_swap p v (SpatialCount.spatialEq p A L hL q)) (unordered A h u).val) +
    pairedTerm o w A h p v L hL u := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  let d := SpatialCount.mapLabel p v A L hL
  have sw (r) : d r.swap = reverseLabel _ (d r) :=
    fiberPairLabel_swap p v (SpatialCount.spatialEq p A L hL r)
  let r := (ordered A h q).val
  unfold pairedTerm
  rw [show (unordered A h ⟦q⟧).val = forgetOrder r from rfl]
  simp only [selfDualAt_iff A (SpatialCount.mapLabel p v A L hL) sw]
  exact split_term _ (d r) _ (sign_unit o w A h q (reg q))

variable [Finite (UnorderedDouble (map A h))]

def remainder : Target (pointedSubgroup p v) :=
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  ∑ u, pairedTerm o w A h p v L hL u

theorem split_sum (reg : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A h q) ≠ 0) :
    signedPointSum o w A h p v L hL =
    iota _ (vectorSum A h (SpatialCount.mapLabel p v A L hL)
     (fun q => fiberPairLabel_swap p v (SpatialCount.spatialEq p A L hL q))) + remainder o w A h p v L hL := by
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  unfold signedPointSum vectorSum remainder
  rw [map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun u _ => split_point o w A h p v L hL reg u)

end SurfaceConcordance.Raised

namespace SurfaceConcordance.Geometric
open Set Topology Raised
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [PathConnectedSpace E]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) (h : C(S × I,ℝ)) (s : Raised.Small h)
    [Finite (UnorderedDouble (Raised.map A.map h))]

include s in
theorem height_split (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (simple : ∀ q, delta A.map h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A.map h) U) :
    signedPointSum o w A.map h p v (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) =
    SignedTarget.iota _ (qLift A p v hp F hf fi gi reg) +
      remainder o w A.map h p v (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) := by
  rw [split_sum _ _ _ _ _ _ _ _ transverse]
  congr 2
  apply Finsupp.ext
  intro D
  let L := A.liftFrom p hp F hf
  let hL := A.liftFrom_projects p hp F hf
  exact (vectorSum_apply A.map h s (SpatialCount.mapLabel p v A.map L hL)
    (fun q => fiberPairLabel_swap p v (SpatialCount.spatialEq p A.map L hL q)) D).trans
      (height_parity A p v hp F hf fi gi reg h s D simple)
end SurfaceConcordance.Geometric
