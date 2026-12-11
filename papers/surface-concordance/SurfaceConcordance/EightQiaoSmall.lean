import SurfaceConcordance.EightQiaoCoordinates
import SurfaceConcordance.EightQiaoMain

/-! Compatibility with the earlier signed sum in Proposition 3.2. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (A : Track f g)

  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (s : S) {x : X} (b : Path x (f s)) (h : C(S × I,ℝ))
  (hb : ∀ᶠ t in 𝓝 (0:I), ∀ z, h (z,t) = 0)
  (ht : ∀ᶠ t in 𝓝 (1:I), ∀ z, h (z,t) = 0)

def wrap : Track (flat f) (flat g) where
  map := circleMap A.map h
  bottom := by
    filter_upwards [A.bottom,hb] with t ha hr z
    simp [circleMap,ha z,hr z,flat]
  top := by
    filter_upwards [A.top,ht] with t ha hr z
    simp [circleMap,ha z,hr z,flat]
  interior := A.interior

theorem angle_wrap : angle (wrap A h hb ht) = h := by
  let F := wrap A h hb ht
  apply ContinuousMap.ext
  rintro ⟨z,t⟩
  have c : Continuous fun t : I => (z,t) := continuous_const.prodMk continuous_id
  exact congrFun ((AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
    ((angle F).continuous.comp c) (h.continuous.comp c)
    (funext fun r => angle_lifts F (z,r)) 0 ((angle_zero F z).trans (hb.self_of_nhds z).symm)) t

variable (small : Small h)

theorem small_point (u : UnorderedDouble (circleMap A.map h)) :
    let K := coverFor s b
    point (wrap A h hb ht) o w s b u =
      circleSignedPoint o w A.map h small K.projection K.point (initialPathLift A s b)
        (initialPathLift_projects A s b) u := by
  let F := wrap A h hb ht
  let r := Quotient.out u
  have coords := ordered_coordinates F s b r
  have wind : (orderedIndex F s b r).2 = 0 := by
    have e := coords.2
    unfold F at e
    rw [angle_wrap, ((circleMap_eq A.map h small _ _).mp r.property.2).2, sub_self] at e
    exact_mod_cast e
  have sg : sign F o w r = intersectionSign o w A.map h (fromCircle A.map h small r) := by
    unfold sign frame F
    have same : (fromCircle A.map h small r).val = r.val :=
      congrArg (fun p => p.val.val) ((ordered A.map h).apply_symm_apply (orderedCircle A.map h small r))
    unfold intersectionSign doubleMatrix
    rw [angle_wrap,same]
    rfl
  have eq : point F o w s b u = sign F o w r • SignedTarget.basisClass _ (orderedIndex F s b r) :=
    congrArg (point F o w s b) (Quotient.out_eq u).symm
  dsimp only
  rw [eq,sg]
  unfold circleSignedPoint
  dsimp only
  rw [pathIndex_eq A.map h small]
  exact congrArg (fun i => intersectionSign o w A.map h (fromCircle A.map h small r) •
    SignedTarget.basisClass _ i) (Prod.ext coords.1 wind)

/-- The unrestricted signed sum recovers the previous small-height sum
exactly, including the specified marking, orientation and sign. -/
theorem mu_small [Finite (UnorderedDouble (Raised.map A.map h))]
    [Finite (UnorderedDouble (wrap A h hb ht).map)] :
    mu (wrap A h hb ht) o w s b = preferredCircleSum o w A s b h small := by
  letI := Fintype.ofFinite (UnorderedDouble (Raised.map A.map h))
  letI := Fintype.ofEquiv _ (circleEquiv A.map h small).toEquiv
  unfold mu preferredCircleSum circleSignedSum
  dsimp only
  apply congrArg (coverFor s b).signedEquiv
  have same : Fintype.ofFinite (UnorderedDouble (wrap A h hb ht).map) =
      (inferInstance : Fintype (UnorderedDouble (circleMap A.map h))) := Subsingleton.elim _ _
  rw [same]
  exact Finset.sum_congr rfl fun u _ => small_point A o w s b h hb ht small u

end SurfaceConcordance.Qiao.Full
