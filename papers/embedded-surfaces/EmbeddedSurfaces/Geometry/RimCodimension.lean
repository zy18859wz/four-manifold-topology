import EmbeddedSurfaces.Geometry.RimConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Local nonseparation by a closed smoothly embedded submanifold of real
codimension two. -/

noncomputable section
open Set Function Filter Topology Manifold Metric
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

/-- A subset meeting every sufficiently small neighborhood in a connected
nonempty set is connected when the whole space is connected. -/
theorem connected_of_connected_traces {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (s : Set X) (H : ∀ x (U : Set X), IsOpen U → x ∈ U →
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V ∩ s)) : IsConnected s := by
  have hden : Dense s := by
    intro x
    apply _root_.mem_closure_iff.mpr
    intro U ho hx
    obtain ⟨V, _, _, hv, ht⟩ := H x U ho hx
    exact ht.nonempty.mono (inter_subset_inter_left _ hv)
  refine ⟨hden.nonempty, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  intro a b ha hb hab hdis
  have hD : Disjoint (closure (s ∩ a)) (closure (s ∩ b)) := by
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨V, ho, hx, _, ht⟩ := H x univ isOpen_univ (mem_univ x)
    obtain ⟨y, hyv, hys, hya⟩ := _root_.mem_closure_iff.mp hxa V ho hx
    obtain ⟨z, hzv, hzs, hzb⟩ := _root_.mem_closure_iff.mp hxb V ho hx
    have hh : (V ∩ s) ∩ (a ∩ b) = ∅ :=
      eq_empty_of_subset_empty (hdis ▸ inter_subset_inter_left (a ∩ b) (inter_subset_right (s := V)))
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp ht.2 a b ha hb
        (inter_subset_right.trans hab) hh with hl | hr
    · exact (Set.eq_empty_iff_forall_notMem.mp hdis) z ⟨hzs, hl ⟨hzv,hzs⟩, hzb⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hdis) y ⟨hys, hya, hr ⟨hyv,hys⟩⟩
  have hcov : univ ⊆ closure (s ∩ a) ∪ closure (s ∩ b) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hab, hden.closure_eq]
  rcases isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ |>.mp isPreconnected_univ
      _ _ isClosed_closure isClosed_closure hcov hD with h | h
  · exact Or.inl ((subset_univ _).trans (h.trans (closure_minimal inter_subset_right ha)))
  · exact Or.inr ((subset_univ _).trans (h.trans (closure_minimal inter_subset_right hb)))

private theorem puncturedDisk_connected {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0 : ℂ) r ∩ ({0} : Set ℂ)ᶜ) := by
  let d := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have dc : Continuous d := OpenPartialHomeomorph.continuous_univBall _ _
  have hinj : Injective d := (d.isOpenEmbedding (by simp [d])).injective
  have hzero : d 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have he : d '' ({0}ᶜ : Set ℂ) = ball (0 : ℂ) r ∩ ({0} : Set ℂ)ᶜ := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨by simpa [d, OpenPartialHomeomorph.univBall_target _ hr] using
        d.map_source (show p ∈ d.source by simp [d]), fun h => hp (hinj (h.trans hzero.symm))⟩
    · rintro ⟨hz, hne⟩
      have ht : z ∈ d.target := by simpa [d, OpenPartialHomeomorph.univBall_target _ hr] using hz
      refine ⟨d.symm z, fun h => hne ?_, d.right_inv ht⟩
      change d.symm z = 0 at h
      rw [← d.right_inv ht, h, hzero]; rfl
  rw [← he]
  exact (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) (0 : ℂ)).image _ dc.continuousOn

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
  {S X : Type} [TopologicalSpace S] [ChartedSpace A S] [TopologicalSpace X] [ChartedSpace B X]
  {f : S → X}

private theorem complexNormal {x : S} (dim : Module.finrank ℝ B = Module.finrank ℝ A + 2)
    (hi : IsImmersionAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x) :
    IsImmersionAtOfComplement ℂ 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x := by
  let w := hi.isImmersionAtOfComplement_complement
  have : FiniteDimensional ℝ (A × hi.complement) :=
    FiniteDimensional.of_injective w.equiv.toLinearMap w.equiv.injective
  have : FiniteDimensional ℝ hi.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ A _) LinearMap.inr_injective
  have hh := w.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, dim, Nat.add_left_cancel_iff] at hh
  exact w.trans_F (ContinuousLinearEquiv.ofFinrankEq (hh.trans Complex.finrank_real_complex.symm))

/-- Every point on the image has arbitrarily small ambient neighborhoods whose
intersection with the complement is connected. Smooth charts straighten the
surface, and the embedding property excludes other sheets. -/
theorem local_complement {x : S} (hf : Topology.IsEmbedding f)
    (h : IsImmersionAtOfComplement ℂ 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x)
    (U : Set X) (hU : IsOpen U) (hxU : f x ∈ U) :
    ∃ V, IsOpen V ∧ f x ∈ V ∧ V ⊆ U ∧ IsConnected (V ∩ (range f)ᶜ) := by
  obtain ⟨O, hO, hpre⟩ := hf.isInducing.isOpen_iff.mp h.domChart.open_source
  let d := h.codChart.trans h.equiv.symm.toHomeomorph.toOpenPartialHomeomorph
  have hs : d.source = h.codChart.source := by simp [d, OpenPartialHomeomorph.trans_source]
  have hfO : f x ∈ O := by
    change x ∈ f ⁻¹' O
    rw [hpre]; exact h.mem_domChart_source
  have formula {a : S} (ha : a ∈ h.domChart.source) :
      d (f a) = (h.domChart a, 0) := by
    have e := h.writtenInCharts ((h.domChart.extend 𝓘(ℝ, A)).map_source
      (show a ∈ (h.domChart.extend 𝓘(ℝ, A)).source by simpa only [OpenPartialHomeomorph.extend_source] using ha))
    change h.codChart (f (h.domChart.symm (h.domChart a))) = h.equiv (h.domChart a, 0) at e
    change h.equiv.symm (h.codChart (f a)) = _
    rw [h.domChart.left_inv ha] at e
    rw [e, ContinuousLinearEquiv.symm_apply_apply]
  let center := (h.domChart x, (0 : ℂ))
  have hfc : d (f x) = center := formula h.mem_domChart_source
  have hfs : f x ∈ d.source := hs ▸ h.mem_codChart_source
  let W := (d.target ∩ d.symm ⁻¹' (U ∩ O)) ∩ Prod.fst ⁻¹' h.domChart.target
  have hW : IsOpen W := (d.isOpen_inter_preimage_symm (hU.inter hO)).inter
    (h.domChart.open_target.preimage continuous_fst)
  have hcW : center ∈ W := by
    refine ⟨⟨hfc ▸ d.map_source hfs, ?_⟩, h.domChart.map_source h.mem_domChart_source⟩
    change d.symm center ∈ U ∩ O
    rw [← hfc, d.left_inv hfs]
    exact ⟨hxU, hfO⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW _ hcW
  let V := d.source ∩ d ⁻¹' ball center r
  have normal {q : A × ℂ} (hq : q ∈ ball center r) :
      d.symm q ∈ range f ↔ q.2 = 0 := by
    have good := hball hq
    constructor
    · rintro ⟨a, ha⟩
      have ha' : a ∈ h.domChart.source := by
        rw [← hpre]; change f a ∈ O; rw [ha]; exact good.1.2.2
      have he := formula ha'
      rw [ha, d.right_inv good.1.1] at he
      exact congrArg Prod.snd he
    · intro hn
      let a := h.domChart.symm q.1
      have ha : a ∈ h.domChart.source := h.domChart.map_target good.2
      refine ⟨a, ?_⟩
      have he : d (f a) = q := (formula ha).trans (Prod.ext (h.domChart.right_inv good.2) hn.symm)
      exact (d.left_inv (hs ▸ h.source_subset_preimage_source ha)).symm.trans (congrArg d.symm he)
  refine ⟨V, d.isOpen_inter_preimage isOpen_ball, ⟨hfs, by change d (f x) ∈ ball center r; rw [hfc]; exact mem_ball_self hr⟩, ?_, ?_⟩
  · rintro y ⟨hy, hz⟩
    have hyu : d.symm (d y) ∈ U := (hball hz).1.2.1
    rwa [d.left_inv hy] at hyu
  · let P := ball (h.domChart x) r ×ˢ (ball (0 : ℂ) r ∩ ({0} : Set ℂ)ᶜ)
    have char (p : A × ℂ) : p ∈ P ↔ p ∈ ball center r ∧ p.2 ≠ 0 := by
      rw [show ball center r = ball (h.domChart x) r ×ˢ ball (0 : ℂ) r from (ball_prod_same ..).symm]
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
      tauto
    have heq : d.symm '' P = V ∩ (range f)ᶜ := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨hb, hn⟩ := (char p).mp hp
        have ht := (hball hb).1.1
        exact ⟨⟨d.map_target ht, by change d (d.symm p) ∈ ball center r; rwa [d.right_inv ht]⟩,
          fun hm => hn ((normal hb).mp hm)⟩
      · rintro ⟨⟨hs', hb⟩, hn⟩
        refine ⟨d y, (char _).mpr ⟨hb, fun hz => hn ?_⟩, d.left_inv hs'⟩
        have he := (normal hb).mpr hz
        rwa [d.left_inv hs'] at he
    rw [← heq]
    exact ((isConnected_ball (x := h.domChart x) hr).prod (puncturedDisk_connected hr)).image _
      (d.continuousOn_symm.mono fun p hp => (hball ((char p).mp hp).1).1.1)

/-- A closed smooth embedding in real codimension two has path-connected
open complement in a connected ambient smooth manifold. -/
theorem codimensionTwo_pathConnected [ConnectedSpace X] [IsManifold 𝓘(ℝ, B) ∞ X]
    (dim : Module.finrank ℝ B = Module.finrank ℝ A + 2)
    (hf : IsSmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f) (closedImage : IsClosed (range f)) :
    PathConnectedSpace (OpenComplement f) := by
  have hloc : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace B X
  have hopen := closedImage.isOpen_compl
  have : LocallyPathConnectedSpace (OpenComplement f) := hopen.locallyPathConnectedSpace
  have : ConnectedSpace (OpenComplement f) := isConnected_iff_connectedSpace.mp
    (connected_of_connected_traces (range f)ᶜ (by
      intro x U hU hx
      by_cases h : x ∈ range f
      · obtain ⟨a, rfl⟩ := h
        exact local_complement hf.isEmbedding (complexNormal dim (hf.isImmersion.isImmersionAt a)) U hU hx
      · obtain ⟨V, ⟨hV, hxV, hc⟩, hs⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
          ((hU.inter hopen).mem_nhds (show x ∈ U ∩ (range f)ᶜ from ⟨hx,h⟩))
        refine ⟨V, hV, hxV, hs.trans inter_subset_left, ?_⟩
        change V ⊆ U ∩ (range f)ᶜ at hs
        rw [inter_eq_self_of_subset_left (hs.trans inter_subset_right)]
        exact hc.isConnected))
  exact PathConnectedSpace.of_locallyPathConnectedSpace

end

theorem surfaceComplement_pathConnected {X : ClosedOriented 4} (F : SurfaceIn X) :
    PathConnectedSpace (OpenComplement F.parametrization) := by
  apply codimensionTwo_pathConnected (A := Euclid 2) (B := Euclid 4) (by simp [Euclid])
    F.embedded
  exact (F.embedded.contMDiff.continuous.isClosedEmbedding F.embedded.isEmbedding.injective).isClosed_range

private theorem straight_closedEmbedding : Topology.IsClosedEmbedding straight := by
  have hr : range straight = (Prod.snd ⁻¹' ({0} : Set ℂ)) := by
    ext b
    constructor
    · rintro ⟨t, rfl⟩; rfl
    · intro h; exact ⟨b.1, Prod.ext rfl h.symm⟩
  exact ⟨isEmbedding_prodMkLeft 0, hr ▸ (isClosed_singleton.preimage continuous_snd)⟩

theorem LongArc.closedEmbedding (k : LongArc) : Topology.IsClosedEmbedding k.arc := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap k.continuous k.injective
  intro s hs
  let tails : Set ℝ := {t | 1 ≤ |t|}
  have htail : IsClosed tails := isClosed_le continuous_const continuous_abs
  have he : k.arc '' s = k.arc '' (s ∩ Icc (-1 : ℝ) 1) ∪ straight '' (s ∩ tails) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hc : |t| ≤ 1
      · exact Or.inl ⟨t, ⟨ht, abs_le.mp hc⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨ht, le_of_not_ge hc⟩, (k.straightOutside t (le_of_not_ge hc)).symm⟩
    · rintro (⟨t, ⟨ht,_⟩, rfl⟩ | ⟨t, ⟨ht,hc⟩, rfl⟩)
      · exact ⟨t,ht,rfl⟩
      · exact ⟨t,ht,k.straightOutside t hc⟩
  rw [he]
  exact ((isCompact_Icc.inter_left hs).image k.continuous).isClosed.union
    (straight_closedEmbedding.isClosedMap _ (hs.inter htail))

private theorem straight_immersion (t : ℝ) :
    IsImmersionAtOfComplement ℂ 𝓘(ℝ, ℝ) sliceModel ∞ straight t := by
  apply IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    (show ContinuousAt straight t from continuousAt_id.prodMk continuousAt_const) (ContinuousLinearEquiv.refl ℝ Slice)
  intro x _
  rfl

theorem LongArc.smoothEmbedding (k : LongArc) : IsSmoothEmbedding 𝓘(ℝ, ℝ) sliceModel ∞ k.arc := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℂ) ?_, k.closedEmbedding.isEmbedding⟩
  intro t
  obtain ⟨d, hd, he⟩ := k.localForm t
  exact (postcomposePartial (continuous_id.prodMk continuous_const) (straight_immersion t) d hd).congr_of_eventuallyEq he.symm

theorem LongArc.complement_pathConnected (k : LongArc) : PathConnectedSpace (OpenComplement k.arc) :=
  codimensionTwo_pathConnected (A := ℝ) (B := Slice)
    (by simp [Slice, Module.finrank_prod, Complex.finrank_real_complex]) k.smoothEmbedding
    k.closedEmbedding.isClosed_range

theorem Coordinates.inside_pathConnected_unconditional {X : ClosedOriented 4} {F : SurfaceIn X}
    (c : Coordinates F) (k : LongArc) : PathConnectedSpace (c.inside k) := by
  have := k.complement_pathConnected
  exact c.inside_pathConnected k

end EmbeddedSurfaces.Geometry.Rim
