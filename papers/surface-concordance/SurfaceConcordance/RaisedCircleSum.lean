import SurfaceConcordance.RaisedSum

/-! The circle-valued height sum, using the two actual path projections
in the product cover. The ordering and paths used in its definition
can be replaced independently at each unordered point. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Geometric SignedTarget
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [PathConnectedSpace E] [T2Space S]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I))
    (h : C(S × I,ℝ)) (s : Small h)
    (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (A z).1)

def circleSignedPoint (u : UnorderedDouble (circleMap A h)) : Target (pointedSubgroup p v) :=
  let q := Quotient.out u
  intersectionSign o w A h (fromCircle A h s q) •
    basisClass _ (pathIndex A h p v L hL q (PathConnectedSpace.somePath _ _) (PathConnectedSpace.somePath _ _))

theorem circleSignedPoint_eq (u : UnorderedDouble (circleMap A h)) :
    circleSignedPoint o w A h s p v L hL u =
      signedPoint o w A h p v L hL ((circleEquiv A h s).symm u) := by
  let q := Quotient.out u
  have e : (circleEquiv A h s).symm u = forgetOrder (fromCircle A h s q) :=
    (circleEquiv A h s).symm_apply_eq.mpr
      ((Quotient.out_eq u).symm.trans (fromCircle_circuit A h s q).symm)
  rw [e]
  exact (signedPoint_eq_paths o w A h s p v L hL q
    (PathConnectedSpace.somePath _ _) (PathConnectedSpace.somePath _ _)).symm

theorem circleSignedPoint_of_paths (q : OrderedDouble (circleMap A h))
    (a : Path (v,(0:ℝ)) (productLift h L q.val.1))
    (b : Path (v,(0:ℝ)) (productLift h L q.val.2)) :
    circleSignedPoint o w A h s p v L hL (forgetOrder q) =
      intersectionSign o w A h (fromCircle A h s q) • basisClass _ (pathIndex A h p v L hL q a b) := by
  rw [circleSignedPoint_eq]
  have e : (circleEquiv A h s).symm (forgetOrder q) = forgetOrder (fromCircle A h s q) :=
    (circleEquiv A h s).symm_apply_eq.mpr (fromCircle_circuit A h s q).symm
  rw [e]
  exact signedPoint_eq_paths o w A h s p v L hL q a b

variable [Finite (UnorderedDouble (map A h))]

def circleSignedSum : Target (pointedSubgroup p v) :=
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  letI := Fintype.ofEquiv _ (circleEquiv A h s).toEquiv
  ∑ u, circleSignedPoint o w A h s p v L hL u

theorem circleSignedSum_eq :
    circleSignedSum o w A h s p v L hL = signedPointSum o w A h p v L hL := by
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  letI := Fintype.ofEquiv _ (circleEquiv A h s).toEquiv
  exact Fintype.sum_equiv (circleEquiv A h s).symm.toEquiv _ _ (circleSignedPoint_eq o w A h s p v L hL)
end SurfaceConcordance.Raised
