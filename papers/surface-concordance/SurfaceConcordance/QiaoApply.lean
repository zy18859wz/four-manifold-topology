import SurfaceConcordance.QiaoInput
import SurfaceConcordance.QiaoClock
import SurfaceConcordance.QiaoIdentity
import SurfaceConcordance.Straighten

/-! Apply the sign calculation to the unsplit invariant. Control the
bottom subgroup of the product cover using the preferred lift. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Raised Topology Qiao
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) {f g : C(S,X)}
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (A : Track f g) (base : S) {x : X} (b : Path x (f base))
    (h : C(S × I,ℝ)) (s : Raised.Small h)
    (hb : ∀ᶠ t in 𝓝 (0:I), ∀ z, h (z,t) = 0) (ht : ∀ᶠ t in 𝓝 (1:I), ∀ z, h (z,t) = 0)

include hb in
theorem raised_bottom_onto :
    Function.Surjective (FundamentalGroup.map (Qiao.bottom
      (productLift h (initialPathLift A base b))) base) := by
  let C := coverFor base b
  let _ := chart_locallyPathConnected (M:=S) (𝓡 2)
  let _ := chart_pathConnected (M:=S) (𝓡 2)
  have e : Qiao.bottom (productLift h (initialPathLift A base b)) =
      (zeroReal C.Total).comp (C.preferred f base b) := by
    ext z
    · exact A.liftFrom_start C.projection C.covering (C.preferred f base b)
        (C.preferred_spec f base b).2.1 z
    · exact hb.self_of_nhds z
  rw [e]
  exact bottom_surjective _ base (C.preferred_spec f base b).2.2

include ef eg hb ht in
/-- Pass from a vanishing unsplit self-intersection invariant to a smooth
embedded concordance of the right relative class. -/
theorem cancel_unsplit [PathConnectedSpace (S × I)] [Finite (UnorderedDouble (circleMap A.map h))]
    (imm : IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (triple : ∀ u v r, A.map u = A.map v → A.map u = A.map r → u = v ∨ u = r ∨ v = r)
    (ν : Path ((coverFor base b).point,(0:ℝ)) (productLift h (initialPathLift A base b) (base,0)))
    (unsplit : qiaoMu o w A base b h s ν = 0) :
    ∃ C, IsCircleConcordance f g C ∧ ContinuousMap.HomotopicRel (circleMap A.map h) C (circleEnds S) := by
  let K := coverFor base b
  let L := initialPathLift A base b
  let hL := initialPathLift_projects A base b
  let P := productProjection K.projection
  let V := (K.point,(0:ℝ))
  let T := productLift h L
  let τ := productLift_projects A.map h K.projection L hL
  have img : HasWhiskeredImage P V (P.comp (Qiao.bottom T)) base (ν.map P.continuous) :=
    whiskered_range P V (Qiao.bottom T) base (raised_bottom_onto A base b h hb) ν
  have noThree (u v r) (uv : circleMap A.map h u = circleMap A.map h v)
      (ur : circleMap A.map h u = circleMap A.map h r) : u = v ∨ u = r ∨ v = r :=
    triple u v r ((circleMap_eq A.map h s _ _).mp uv).1 ((circleMap_eq A.map h s _ _).mp ur).1
  obtain ⟨C,emb,⟨R⟩⟩ := External.qiao_cancellation o w ef eg A h s hb ht
    (isCircleImmersion_of_real _ _ imm) (fun d => transverse _) noThree
    P V (productProjection_covering _ K.covering) T τ base ν img unsplit
  have fixed (u : S × I) (hu : u ∈ circleEnds S) : C u = circleMap A.map h u :=
    (R.apply_one u).symm.trans (R.eq_fst 1 hu)
  have lo (z : S) : C (z,0) = ((f z,0),0) := by
    rw [fixed _ (Or.inl rfl)]
    simp [circleMap,A.bottom.self_of_nhds z,hb.self_of_nhds z]
  have hi (z : S) : C (z,1) = ((g z,0),1) := by
    rw [fixed _ (Or.inr rfl)]
    simp [circleMap,A.top.self_of_nhds z,ht.self_of_nhds z]
  obtain ⟨D,eD,rel⟩ := Qiao.normalize C emb lo hi
  exact ⟨D,eD,ContinuousMap.HomotopicRel.trans ⟨R⟩ rel⟩

include ef eg hb ht in
/-- The cancellation step for the actual raised maps. The input vanishing
is in the split target of the manuscript, based using the given access path.
The unsplit target and the image hypothesis are recomputed here. -/
theorem cancel_preferred [Finite (UnorderedDouble (Raised.map A.map h))]
    (imm : IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (triple : ∀ u v r, A.map u = A.map v → A.map u = A.map r → u = v ∨ u = r ∨ v = r)
    (zero : preferredCircleSum o w A base b h s = 0) :
    ∃ C, IsCircleConcordance f g C ∧ ContinuousMap.HomotopicRel (circleMap A.map h) C (circleEnds S) := by
  let _ := chart_pathConnected (M:=S × I) (cyl 2)
  let _ : Finite (UnorderedDouble (circleMap A.map h)) := Finite.of_equiv _ (circleEquiv A.map h s).toEquiv
  let K := coverFor base b
  let L := initialPathLift A base b
  let hL := initialPathLift_projects A base b
  let P := productProjection K.projection
  let V := (K.point,(0:ℝ))
  let T := productLift h L
  let τ := productLift_projects A.map h K.projection L hL
  let ν : Path V (T (base,0)) := PathConnectedSpace.somePath _ _
  have vanish : circleSignedSum o w A.map h s K.projection K.point L hL = 0 :=
    K.signedEquiv.injective (zero.trans (map_zero K.signedEquiv).symm)
  have unsplit : Qiao.mu (circleMap A.map h) (circleSign o w A.map h s) P V T τ (base,0) ν = 0 := by
    exact (push_sum o w A.map h s K.projection K.point L hL (base,0) ν).symm.trans
      ((congrArg (push K.projection K.point) vanish).trans (map_zero _))
  exact cancel_unsplit o w ef eg A base b h s hb ht imm transverse triple ν unsplit

include s hb ht in
theorem product_of_generic_raise (H : f.Homotopy g)
    (rel : RelEnds (prescribedTrack H) A) (reg : Generic A)
    (imm : IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (triple : ∀ u v r, A.map u = A.map v → A.map u = A.map r → u = v ∨ u = r ∨ v = r)
    (zero : continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b = 0) : Nonempty (ProductDeformation H) := by
  rw [continuousQ_relEnds _ _ _ _ _ base b _ rel, continuousQ_of_generic _ _ _ _ _ base b reg] at zero
  let _ := chart_pathConnected (M:=S × I) (cyl 2)
  obtain ⟨fin,_⟩ := height_of_transverse o w A base b ef.isEmbedding.injective
    eg.isEmbedding.injective reg h s imm transverse
  let _ : Finite (UnorderedDouble (circleMap A.map h)) := Finite.of_equiv _ (circleEquiv A.map h s).toEquiv
  let ν : Path ((coverFor base b).point,(0:ℝ))
      (productLift h (initialPathLift A base b) (base,0)) := PathConnectedSpace.somePath _ _
  have mu0 := (qiao_zero_iff o w A base b ef.isEmbedding.injective
    eg.isEmbedding.injective reg h s imm transverse ν).mpr zero
  obtain ⟨C,emb,relC⟩ := cancel_unsplit o w ef eg A base b h s hb ht imm transverse triple ν mu0
  exact product_of_raised_concordance H ef eg A rel h hb.self_of_nhds ht.self_of_nhds C emb relC
end SurfaceConcordance.Geometric
