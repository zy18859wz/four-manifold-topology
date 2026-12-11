import SurfaceConcordance.QiaoPaths

/-! The unsplit sum uses paths on the actual two sheets, from the bottom
mark to each preimage, and the ordered sign in an oriented circle chart. -/
noncomputable section
namespace SurfaceConcordance.Qiao
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Geometric Raised
open scoped Manifold ContDiff
variable {M E Y : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace Y]
    [PathConnectedSpace M] (C : C(M,Y × I)) (ε : OrderedDouble C → ℤ)
    (p : C(E,Y)) (v : E) (L : C(M,E)) (hL : ∀ u, p (L u) = (C u).1)
    (m : M) (ν : Path v (L m))

def summand (u : UnorderedDouble C) : Target (pointedSubgroup p v) :=
  let d := Quotient.out u
  ε d • basis _ (sheetLabel p v L m ν (SpatialCount.spatialEq p C L hL d)
    (PathConnectedSpace.somePath _ _) (PathConnectedSpace.somePath _ _))

def mu [Finite (UnorderedDouble C)] : Target (pointedSubgroup p v) :=
  letI := Fintype.ofFinite (UnorderedDouble C)
  ∑ u, summand C ε p v L hL m ν u

theorem summand_eq [PathConnectedSpace E] (u : UnorderedDouble C) :
    summand C ε p v L hL m ν u =
    ε (Quotient.out u) • basis _ (SpatialCount.mapLabel p v C L hL (Quotient.out u)) := by
  unfold summand SpatialCount.mapLabel
  simp only [← label_from_source]

section Product
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [PathConnectedSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [T2Space S] [PathConnectedSpace (S × I)]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : C(S × I,X × I)) (h : C(S × I,ℝ)) (s : Small h)
    (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (A z).1)
    (m : S × I) (ν : Path (v,(0:ℝ)) (productLift h L m))

def circleSign (d : OrderedDouble (circleMap A h)) : ℤ :=
  intersectionSign o w A h (fromCircle A h s d)

theorem product_label (d : OrderedDouble (circleMap A h)) :
    onLabel _ _ (ambientHom p v) (mapsSubgroup p v)
      (SpatialCount.mapLabel p v A L hL (orderedCircle A h s d).val) =
      SpatialCount.mapLabel (productProjection p) (v,0) (circleMap A h) (productLift h L)
        (productLift_projects A h p L hL) d := by
  have eq := ((circleMap_eq A h s _ _).mp d.property.2).2
  have e : p (L d.val.1) = p (L d.val.2) := SpatialCount.spatialEq p A L hL (orderedCircle A h s d).val
  have aux (r t : ℝ) (hr : r = t) (e' : productProjection p (L d.val.1,r) =
      productProjection p (L d.val.2,t)) :
      onLabel _ _ (ambientHom p v) (mapsSubgroup p v) (fiberPairLabel p v _ _ e) =
        fiberPairLabel (productProjection p) (v,0) (L d.val.1,r) (L d.val.2,t) e' := by
    subst t
    exact label_same_height p v _ _ e r
  exact aux _ _ eq (product_pair_eq A h p L hL d)

theorem push_point (u : UnorderedDouble (circleMap A h)) :
    push p v (circleSignedPoint o w A h s p v L hL u) =
    summand (circleMap A h) (circleSign o w A h s) (productProjection p) (v,0)
      (productLift h L) (productLift_projects A h p L hL) m ν u := by
  rw [summand_eq]
  unfold circleSignedPoint
  dsimp only
  rw [pathIndex_eq A h s,map_zsmul]
  exact congrArg (fun x : Target (ambientGroup p v) => circleSign o w A h s (Quotient.out u) • x)
    ((transfer_zero_winding _ _ (ambientHom p v) (mapsSubgroup p v) _).trans
      (congrArg (basis _) (product_label A h s p v L hL (Quotient.out u))))

theorem push_sum [Finite (UnorderedDouble (Raised.map A h))]
    [Finite (UnorderedDouble (circleMap A h))] :
    push p v (circleSignedSum o w A h s p v L hL) =
    mu (circleMap A h) (circleSign o w A h s) (productProjection p) (v,0)
      (productLift h L) (productLift_projects A h p L hL) m ν := by
  letI := Fintype.ofFinite (UnorderedDouble (Raised.map A h))
  letI := Fintype.ofEquiv _ (circleEquiv A h s).toEquiv
  unfold circleSignedSum mu
  rw [map_sum]
  have same : Fintype.ofFinite (UnorderedDouble (circleMap A h)) =
      (inferInstance : Fintype (UnorderedDouble (circleMap A h))) := Subsingleton.elim _ _
  rw [same]
  exact Finset.sum_congr rfl fun u _ => push_point o w A h s p v L hL m ν u

end Product
end SurfaceConcordance.Qiao
