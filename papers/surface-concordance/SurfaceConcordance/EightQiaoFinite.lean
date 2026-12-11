import SurfaceConcordance.EightQiaoTrack
import SurfaceConcordance.JetImmersion

/-! Finiteness for arbitrary windings. In a neighbourhood of any ordered
circle double point the real height difference stays an integer. The
inverse function theorem isolates each such point, also at nonzero integers. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set Jet
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  {f g : C(S,X)} (fi : Function.Injective f) (gi : Function.Injective g)
  (F : Track (flat f) (flat g)) (imm : IsCircleImmersion F.map)
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (tr : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)

include fi gi imm in
theorem locally_injective : IsLocallyInjective F.map := by
  rintro ⟨z,t⟩
  have atEnd (a : I) (ha : t = a) (u : C(S,X)) (iu : Function.Injective u)
      (fixed : ∀ᶠ t in 𝓝 a, ∀ z, F.map (z,t) = (flat u z,t)) :
      ∃ U, IsOpen U ∧ (z,t) ∈ U ∧ InjOn F.map U := by
    obtain ⟨U,hu,ho,ha'⟩ := mem_nhds_iff.mp fixed
    refine ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,ha.symm ▸ ha',?_⟩
    rintro ⟨x,s⟩ hx ⟨y,r⟩ hy eq
    have he : (flat u x,s) = (flat u y,r) := (hu hx x).symm.trans (eq.trans (hu hy y))
    exact Prod.ext (iu (congrArg (fun y => y.1.1) he)) (congrArg (fun a : (X × Raised.Circle) × I => a.2) he)
  by_cases ht : t = 0
  · exact atEnd 0 ht f fi F.bottom
  by_cases ht' : t = 1
  · exact atEnd 1 ht' g gi F.top
  have h : 0 < t ∧ t < 1 := ⟨lt_of_le_of_ne bot_le (Ne.symm ht),lt_of_le_of_ne le_top ht'⟩
  let B := Raised.map (spatial F).map (angle F)
  have target : raisedTrackModel.IsInteriorPoint (B (z,t)) := by
    change B (z,t) ∈ raisedTrackModel.interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,Icc_isInteriorPoint_interior (F.interior z t h.1 h.2)⟩
  obtain ⟨sm,inj⟩ := lifted_immersion F imm
  have a := External.interior_rank (cyl 2) raisedTrackModel (Euc 3)
    (by simp [Euc,Module.finrank_prod]) B (z,t) (cylInterior _ h) target
    (Eventually.of_forall sm) (inj _)
  let φ := a.domChart.extend (cyl 2)
  obtain ⟨V,op,hz,iv⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph.isLocallyInjective (angle F (z,t))
  refine ⟨a.domChart.source ∩ angle F ⁻¹' V,a.domChart.open_source.inter (op.preimage (angle F).continuous),
    ⟨a.mem_domChart_source,hz⟩,?_⟩
  have calc_eq {u : S × I} (hu : u ∈ a.domChart.source) :
      (a.codChart.extend raisedTrackModel) (B u) = a.equiv (φ u,0) := by
    have hs : u ∈ φ.source := by simpa [φ]
    have he := a.writtenInCharts (φ.map_source hs)
    change (a.codChart.extend raisedTrackModel) (B (φ.symm (φ u))) = a.equiv (φ u,0) at he
    rwa [φ.left_inv hs] at he
  intro u hu v hv e
  have ea := iv hu.2 hv.2 ((angle_lifts F u).trans
    ((congrArg (fun y => y.1.2) e).trans (angle_lifts F v).symm))
  have eb : B u = B v := Prod.ext (Prod.ext (congrArg (fun x => x.1.1) e) ea) (congrArg (fun a : (X × Raised.Circle) × I => a.2) e)
  have he := (calc_eq hu.1).symm.trans
    ((congrArg (a.codChart.extend raisedTrackModel) eb).trans (calc_eq hv.1))
  exact φ.injOn (by simpa [φ] using hu.1) (by simpa [φ] using hv.1)
    (congrArg Prod.fst (a.equiv.injective he))

include fi gi imm tr in
theorem isolated (r : OrderedDouble F.map) :
    ∃ U ∈ 𝓝 (drop F r), InjOn (delta (spatial F).map (angle F)) U := by
  let A := spatial F
  let h := angle F
  let q := drop F r
  have sm : ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q) := by
    have sheet (p : S × I) (ht : 0 < p.2 ∧ p.2 < 1) :
        ContDiffAt ℝ ∞ (fun u => raisedCoord w A.map h (A.map p).1 (sourcePoint o p u))
          (sourceCoord o p) := by
      have localMap := ((lifted_immersion F imm).1 p).comp_of_eq (smooth_source o p ht)
        (sourcePoint_coord o p)
      exact ((smooth_target w (Raised.map A.map h p)).comp_of_eq localMap
        (congrArg (Raised.map A.map h) (sourcePoint_coord o p))).contDiffAt
    have left := sheet q.val.1 (double_times A fi gi q.property.1 q.property.2)
    have right := sheet q.val.2 (double_times A fi gi q.property.1.symm q.property.2.symm)
    rw [← q.property.2] at right
    exact ((left.comp (pairCoordinates o A.map q q) contDiffAt_fst).sub
      (right.comp (pairCoordinates o A.map q q) contDiffAt_snd)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  let D := fderiv ℝ (differenceAt o w A.map h q) (pairCoordinates o A.map q q)
  have der : HasFDerivAt (differenceAt o w A.map h q) D (pairCoordinates o A.map q q) :=
    (sm.differentiableAt one_ne_zero).hasFDerivAt
  let sheet := fun (p : S × I) u => raisedCoord w A.map h (A.map r.val.1).1 (sourcePoint o p u)
  have matrix : frame F o w r = LinearMap.toMatrix' (D.toLinearMap.comp signedSplit.toLinearMap) :=
    (difference_matrix (f:=sheet r.val.1) (g:=sheet r.val.2)
      (a:=sourceCoord o r.val.1) (b:=sourceCoord o r.val.2) der).symm
  have bij := tr r
  rw [HeightSigns.frameVolume_eq,matrix,det_split_iff] at bij
  exact delta_injOn_of_invertible o w A.map h q sm
    (LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv der

include fi gi imm tr in
theorem finite [CompactSpace S] : Finite (UnorderedDouble F.map) := by
  have cd : Continuous (drop F) := continuous_subtype_val.subtype_mk _
  have dd := (continuous_delta (spatial F).map (angle F)).comp cd
  have : DiscreteTopology (OrderedDouble F.map) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro r
    obtain ⟨U,hu,iu⟩ := isolated fi gi F imm o w tr r
    obtain ⟨V,op,hv,iv⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph.isLocallyInjective
      (delta (spatial F).map (angle F) (drop F r))
    apply isOpen_iff_mem_nhds.mpr
    rintro x (rfl : x = r)
    filter_upwards [cd.continuousAt.preimage_mem_nhds hu,dd.continuousAt.preimage_mem_nhds
      (op.mem_nhds hv)] with s hs hs'
    exact Subtype.ext (congrArg (fun d : OrderedDouble (spatial F).map => d.val) (iu hs (mem_of_mem_nhds hu)
      (iv hs' hv ((delta_zero F s).trans (delta_zero F _).symm))))
  exact (finite_double F.map (locally_injective fi gi F imm)).2

end SurfaceConcordance.Qiao.Full
