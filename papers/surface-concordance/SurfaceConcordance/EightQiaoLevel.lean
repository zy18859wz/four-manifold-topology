import SurfaceConcordance.EightQiaoClamp
import SurfaceConcordance.BandSixCircle

/-! Collaring a level result while retaining the given initial map. The
angle may wind during the isotopy. The derivative of every time slice
is checked in a real lift, including on the new constant collars. -/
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
  {f g : C(S,X)} (F : Track (flat f) (flat g))

variable (R : C(I × S,X × Raised.Circle)) (k : C(I,I))

def retime : C(I × S,X × Raised.Circle) :=
  ⟨fun z => R (k z.1,z.2),R.continuous.comp ((k.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem retime_embedding (emb : IsCircleEmbedding (circleLevel R))
    (zero : ∀ z, (R (0,z)).2 = 0) (sk : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ k) :
    IsCircleEmbedding (circleLevel (retime R k)) := by
  let a := (ContinuousMap.snd : C(X × Raised.Circle,Raised.Circle)).comp R
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let z : C(S,ℝ) := .const _ 0
  have h₀ (x : S) : a (0,x) = (z x : Raised.Circle) := by simpa [a,z] using zero x
  let h := cov.liftHomotopy a z h₀
  have lifts (y) : (h y : Raised.Circle) = (R y).2 := congrFun (cov.liftHomotopy_lifts a z h₀) y
  obtain ⟨sm,slices⟩ := smooth_lifted_isotopy R emb h lifts
  let b (y : S × I) := ((R (k y.2,y.1)).1,h (k y.2,y.1))
  have sb : ContMDiff (cyl 2) raisedModel ∞ b :=
    sm.comp ((sk.comp contMDiff_snd).prodMk contMDiff_fst)
  constructor
  · apply IsClosedEmbedding.isEmbedding
    apply (circleLevel (retime R k)).continuous.isClosedEmbedding
    rintro ⟨x,t⟩ ⟨y,u⟩ e
    have eq : t = u := congrArg (fun p : (X × Raised.Circle) × I => p.2) e
    subst u
    have hxy : R (k t,x) = R (k t,y) := congrArg (fun p : (X × Raised.Circle) × I => p.1) e
    have same : (x,k t) = (y,k t) := emb.1.injective (Prod.ext hxy rfl)
    have xy : x = y := congrArg Prod.fst same
    exact Prod.ext xy rfl
  · intro u
    refine ⟨fun v => h (k v.2,v.1),Eventually.of_forall fun v => lifts (k v.2,v.1),
      (sb.prodMk contMDiff_snd) u,?_⟩
    exact Jet.graph_injective sb u
      ((slices (k u.2)).isImmersion.mfderiv_injective (by simp) u.1)

theorem tracks_to_level (rel : ContinuousMap.HomotopicRel F.map (circleLevel R) (circleEnds S))
    (emb : IsCircleEmbedding (circleLevel R)) :
    ∃ T : I → Track (flat f) (flat g), T 0 = F ∧ IsCircleEmbedding (T 1).map ∧
      Continuous (fun z : Box S => (T z.1).map z.2) := by
  obtain ⟨k,sk,lo,hi,fix⟩ := clamp_exists F
  obtain ⟨H⟩ := rel
  let m (z : Box S) := ((H (z.1,z.2.1,k z.2.2)).1,(F.interpolate z.1 z.2).2)
  have cm : Continuous m :=
    (H.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (k.continuous.comp continuous_snd.snd)))).fst.prodMk F.continuous_interpolate.snd
  have start (z) : R (0,z) = flat f z := by
    have e : circleLevel R (z,0) = (flat f z,0) :=
      (H.apply_one _).symm.trans ((H.eq_fst 1 (Or.inl rfl : (z,(0:I)) ∈ circleEnds S)).trans
        (F.bottom.self_of_nhds z))
    exact congrArg Prod.fst e
  let T (r : I) : Track (flat f) (flat g) :=
    { map := ⟨fun u => m (r,u),cm.comp (continuous_const.prodMk continuous_id)⟩
      bottom := by
        filter_upwards [lo,F.interpolate_bottom] with t ht hu z
        change ((H (r,z,k t)).1,(F.interpolate r (z,t)).2) = _
        rw [ht,H.eq_fst r (Or.inl rfl : (z,(0:I)) ∈ circleEnds S),F.bottom.self_of_nhds z,hu r z]
      top := by
        filter_upwards [hi,F.interpolate_top] with t ht hu z
        change ((H (r,z,k t)).1,(F.interpolate r (z,t)).2) = _
        rw [ht,H.eq_fst r (Or.inr rfl : (z,(1:I)) ∈ circleEnds S),F.top.self_of_nhds z,hu r z]
      interior := (F.deform r).interior }
  have first : (T 0).map = F.map := by
    apply ContinuousMap.ext
    rintro ⟨z,t⟩
    change ((H (0,z,k t)).1,(F.interpolate 0 (z,t)).2) = _
    rw [H.apply_zero,fix]
    exact Prod.ext rfl (congrArg Prod.snd (F.deform_zero _))
  have last : (T 1).map = circleLevel (retime R k) := by
    apply ContinuousMap.ext
    rintro ⟨z,t⟩
    change ((H (1,z,k t)).1,(F.interpolate 1 (z,t)).2) = _
    rw [H.apply_one]
    exact Prod.ext rfl (Icc.convexComb_one _ _)
  refine ⟨T,?_,?_,cm⟩
  · have ext {A B : Track (flat f) (flat g)} (e : A.map = B.map) : A = B := by
      cases A; cases B; rw [Track.mk.injEq]; exact e
    exact ext first
  · rw [last]
    exact retime_embedding R k emb (fun z => congrArg (fun y : X × Raised.Circle => y.2) (start z)) sk

end SurfaceConcordance.Qiao.Full
