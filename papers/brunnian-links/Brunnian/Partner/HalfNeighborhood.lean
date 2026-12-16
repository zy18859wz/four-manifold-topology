module

public import Brunnian.Partner.Cut
public import Brunnian.Partner.Patch
public import Brunnian.Branched.Local
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Small neighborhoods in a manifold with boundary -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Metric Topology

variable {n : ℕ} {X U : Region} {x : V}

theorem compact_near (m : ManifoldDim n X) (hu : IsOpen U) (hx : x ∈ X ∩ U) :
    ∃ C P : Region, IsCompact C ∧ IsOpen P ∧ x ∈ P ∧ X ∩ P ⊆ C ∧ C ⊆ X ∩ U := by
  obtain ⟨D,Q,hd,hq,hxD,du,f,hf⟩ := nested_chart (m.2.2 _ hx.1) hu hx.2
  have fx := hf.maps ⟨hx.1,hxD⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hq.mem_nhds fx.2)
  obtain ⟨g,hg,lg,_⟩ := hf.inverse_exists
  have cb : IsClosed (half n) :=
    (Relative.closed_plane n).inter (isClosed_le continuous_const (continuous_apply _))
  have c := (isCompact_closedBall (f x) r).inter_left cb
  have s : half n ∩ closedBall (f x) r ⊆ half n ∩ Q := inter_subset_inter Subset.rfl sub
  obtain ⟨W,hw,hxW,k⟩ := preimage_open_at hf.smooth.continuousOn
    ⟨hx.1,hxD⟩ isOpen_ball (mem_ball_self hr)
  refine ⟨_,_,c.image_of_continuousOn (hg.smooth.continuousOn.mono s),hd.inter hw,
    ⟨hxD,hxW⟩,?_,(image_mono s).trans
      (hg.maps.image_subset.trans (inter_subset_inter Subset.rfl du))⟩
  rintro y ⟨hy,hyD,hyW⟩
  exact ⟨f y,⟨(hf.maps ⟨hy,hyD⟩).1,ball_subset_closedBall
    (k ⟨⟨hy,hyD⟩,hyW⟩)⟩,lg ⟨hy,hyD⟩⟩

theorem convex_interior (hn : 1 ≤ n) : Convex ℝ (inside n (half n)) := by
  have eq : inside n (half n) = half n ∩ {y : V | 0 < y 0} := by
    ext y
    rw [inside_half_iff hn]
    exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq]
  exact (Branched.convex_half n).inter
    (convex_halfSpace_gt (f := fun y : V => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ _)

theorem connected_near (m : ManifoldDim n X) (hu : IsOpen U) (hx : x ∈ X ∩ U) :
    ∃ O : Region, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ IsPreconnected (inside n X ∩ O) := by
  obtain ⟨D,Q,hd,hq,hxD,du,f,hf⟩ := nested_chart (m.2.2 _ hx.1) hu hx.2
  have fx := hf.maps ⟨hx.1,hxD⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hq (f x) fx.2
  obtain ⟨W,hw,he,k⟩ := Morse.restrict_target hf
    (show IsOpen (ball (f x) r) from isOpen_ball)
  rw [inter_assoc,inter_assoc,inter_eq_self_of_subset_right sub] at k
  obtain ⟨g,hg,_⟩ := k.inverse_exists
  have e := hg.image_inside n
  rw [inside_inter_open _ _ isOpen_ball,inside_inter_open _ _ (hd.inter hw)] at e
  refine ⟨_,hd.inter hw,⟨hxD,(he x ⟨hx.1,hxD⟩).mpr (mem_ball_self hr)⟩,
    inter_subset_left.trans du,?_⟩
  rw [← e]
  exact ((convex_interior m.1).inter (convex_ball _ _)).isPreconnected.image g
    (hg.smooth.continuousOn.mono (inter_subset_inter inside_subset Subset.rfl))

end Brunnian.Partner
