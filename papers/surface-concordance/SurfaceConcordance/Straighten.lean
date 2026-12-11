import SurfaceConcordance.StraightenStart
import SurfaceConcordance.StraightenLift

/-! Lifting the deformation in the circle product to one in the real
product, with the prescribed initial map of the entire cylinder and the
two original end maps. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 4) ∞ X] [T2Space X] [CompactSpace S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S] [SecondCountableTopology X]
    {f g : C(S,X)} (H : f.Homotopy g)

/-- The covering homotopy starts at zero everywhere and stays at zero on
both ends. The time coordinate in the intermediate target is projected
away only after the terminal embedding has been straightened. -/
theorem lift_circle_deformation (F : C(I × S,X × AddCircle (1:ℝ)))
    (rel : ContinuousMap.HomotopicRel (circleStart H) (circleLevel F) (circleEnds S))
    (emb : IsCircleEmbedding (circleLevel F)) :
    Nonempty (ProductDeformation H) := by
  obtain ⟨P⟩ := rel
  let angle : C(I × S × I,AddCircle (1:ℝ)) := ⟨fun w => (P w).1.2,P.continuous.fst.snd⟩
  have angle0 (u : S × I) : angle (0,u) = 0 :=
    congrArg (fun y => y.1.2) (P.apply_zero u)
  have ends (r : I) (u : S × I) (hu : u ∈ circleEnds S) : angle (r,u) = 0 :=
    congrArg (fun y => y.1.2) (P.eq_fst r hu)
  obtain ⟨v,lifts,start,fixed⟩ := exists_real_height_rel angle (circleEnds S) angle0 ends
  let h : C(I × S,ℝ) := ⟨fun u => v (1,u.2,u.1),
    v.continuous.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))⟩
  have liftF (u : I × S) : (h u : AddCircle (1:ℝ)) = (F u).2 :=
    (lifts (1,u.2,u.1)).trans (congrArg (fun y => y.1.2) (P.apply_one (u.2,u.1)))
  obtain ⟨smooth,slices⟩ := smooth_lifted_isotopy F emb h liftF
  let G : C(I × I × S,X × ℝ) :=
    ⟨fun w => ((P (w.1,w.2.2,w.2.1)).1.1,v (w.1,w.2.2,w.2.1)),
      (P.continuous.fst.fst.prodMk v.continuous).comp
        (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst))⟩
  have finish (u : I × S) : G (1,u) = ((F u).1,h u) :=
    Prod.ext (congrArg (fun y => y.1.1) (P.apply_one (u.2,u.1))) rfl
  refine ⟨⟨G,?_,?_,?_,?_,?_⟩⟩
  · exact fun t z => Prod.ext (congrArg (fun y => y.1.1) (P.apply_zero (z,t))) (start (z,t))
  · intro r z
    have hz : (z,(0:I)) ∈ circleEnds S := Or.inl rfl
    exact Prod.ext ((congrArg (fun y => y.1.1) (P.eq_fst r hz)).trans (H.apply_zero z))
      (fixed r (z,0) hz)
  · intro r z
    have hz : (z,(1:I)) ∈ circleEnds S := Or.inr rfl
    exact Prod.ext ((congrArg (fun y => y.1.1) (P.eq_fst r hz)).trans (H.apply_one z))
      (fixed r (z,1) hz)
  · rw [funext finish]
    exact smooth
  · intro t
    rw [funext (fun z => finish (t,z))]
    exact slices t

variable [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)

include ef eg in
/-- The deformation supplied by the embedded clause is applied to this
particular cylinder, in its relative homotopy class. -/
theorem product_of_circle_concordance
    (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) (emb : IsCircleConcordance f g C)
    (rel : ContinuousMap.HomotopicRel (circleStart H) C (circleEnds S)) :
    Nonempty (ProductDeformation H) := by
  obtain ⟨F,straight,level⟩ := External.bpt_embedded ef eg C emb
  exact lift_circle_deformation H F (rel.trans straight) level

include ef eg in
/-- The original homotopy, followed by the perturbation, height, cancellation
and straightening deformations. The lifted isotopy has the prescribed ends. -/
theorem product_of_raised_concordance (A : Track f g) (relA : RelEnds (prescribedTrack H) A)
    (h : C(S × I,ℝ)) (hb : ∀ z, h (z,0) = 0) (ht : ∀ z, h (z,1) = 0)
    (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) (emb : IsCircleConcordance f g C)
    (rel : ContinuousMap.HomotopicRel (Raised.circleMap A.map h) C (circleEnds S)) :
    Nonempty (ProductDeformation H) :=
  product_of_circle_concordance H ef eg C emb ((circleStart_to_raised H A relA h hb ht).trans rel)
end SurfaceConcordance.Geometric
