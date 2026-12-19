module

public import Formal.LiftMetric

@[expose] public section
noncomputable section
namespace Niu
open Set Topology Metric
open scoped Manifold ContDiff

local notation "JM" => 𝓘(ℝ, Euc4)

namespace Deck
variable {G M X : Type} [Group G] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MetricSpace X] (d : Deck G M X)

include d in
/-- An evenly covered neighborhood contains a compact neighborhood downstairs.
Taking its copy in the specified sheet gives local compactness upstairs. -/
theorem local_compact : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    obtain ⟨e,hx,-⟩ := d.cov.isLocalHomeomorph x
    obtain ⟨K,hK,hi,hsub⟩ := exists_compact_subset e.open_target (e.map_source hx)
    refine ⟨e.symm '' K, hK.image_of_continuousOn (e.symm.continuousOn.mono hsub), ?_⟩
    rw [← e.symm_map_nhds_eq hx]
    exact Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hi)

/-- Cocompactness follows from compactness downstairs, before choosing a metric. -/
theorem compact_cover : CocompactDeck d.ρ := by
  let : WeaklyLocallyCompactSpace X := d.local_compact
  choose K hK hx using fun x : X => exists_compact_mem_nhds x
  let U (x : X) := d.p '' interior (K x)
  have ho (x : X) : IsOpen (U x) := d.cov.isOpenMap _ isOpen_interior
  have hu : (univ : Set M) ⊆ ⋃ x, U x := by
    intro y _
    obtain ⟨x,rfl⟩ := d.onto y
    exact mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hx x),rfl⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho hu
  refine ⟨⋃ x ∈ T, K x, T.finite_toSet.isCompact_biUnion (fun i _ => hK i), ?_⟩
  intro y
  obtain ⟨x,hx,z,hz,hp⟩ := mem_iUnion₂.mp (hT (mem_univ (d.p y)))
  obtain ⟨g,hg⟩ := (d.fiber z y).mp hp
  exact ⟨g,z,mem_iUnion₂.mpr ⟨x,hx,interior_subset hz⟩,hg⟩

end Deck

namespace LiftedMetric
variable {M X : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold JM ∞ M]
  [MetricSpace X] {m : SmoothMetric M} {p : X → M}

/-- Split a minimizing segment at the fraction determined by the two radii. -/
theorem split_ball (h : LiftedMetric m p) (x y : X) (r ε : ℝ) (hr : 0 ≤ r)
    (he : 0 < ε) (hy : y ∈ closedBall x (r + ε)) :
    ∃ z ∈ closedBall x r, dist y z ≤ ε := by
  obtain ⟨c,hx,hy',hs⟩ := h.segments x y
  have hd : dist x y ≤ r+ε := (dist_comm _ _).trans_le (mem_closedBall.mp hy)
  have hp := add_pos_of_nonneg_of_pos hr he
  let t : unitInterval := ⟨r/(r+ε), div_nonneg hr hp.le, (div_le_one hp).mpr (by linarith)⟩
  have hf : (r + ε) * t.val = r := mul_div_cancel₀ _ hp.ne'
  refine ⟨c t,mem_closedBall.mpr ?_,?_⟩
  · have hh := hs t 0
    rw [hx, show (↑(0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg t.property.1] at hh
    exact hh.trans_le ((mul_le_mul_of_nonneg_right hd t.property.1).trans_eq hf)
  · have hh := hs 1 t
    rw [hy', show (↑(1 : unitInterval) : ℝ) = 1 from rfl, abs_of_nonneg (sub_nonneg.mpr t.property.2)] at hh
    refine hh.trans_le ((mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr t.property.2)).trans_eq ?_)
    rw [mul_sub, hf, mul_one]
    ring

/-- Once the fundamental compactum has one compact closed thickening, finitely
many of its translates cover the next larger ball. This proves metric properness. -/
theorem properSpace {G : Type} [Group G] [T2Space M] [CompactSpace M]
    (d : Deck G M X) (h : LiftedMetric m d.p) : ProperSpace X := by
  let : WeaklyLocallyCompactSpace X := d.local_compact
  obtain ⟨K,hK,cover⟩ := d.compact_cover
  obtain ⟨ε,hε,hTh⟩ := hK.exists_isCompact_cthickening
  have hi (g : G) : Isometry (d.ρ g) := h.isometry h (d.ρ g) (d.project g)
  have claim (x : X) (n : ℕ) : IsCompact (closedBall x ((n:ℝ)*ε)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      let T := {g : G | ∃ z ∈ K, d.ρ g z ∈ closedBall x ((n:ℝ)*ε)}
      have hT : T.Finite := d.proper _ _ hK ih
      have hc : IsCompact (⋃ g ∈ T, d.ρ g '' cthickening ε K) :=
        hT.isCompact_biUnion (fun g _ => hTh.image (d.ρ g).continuous)
      refine hc.of_isClosed_subset isClosed_closedBall ?_
      intro y hy
      obtain ⟨z,hz,hz'⟩ := h.split_ball x y _ _ (by positivity) hε hy
      obtain ⟨g,w,hw,rfl⟩ := cover z
      have hu : dist ((d.ρ g).symm y) w ≤ ε := by
        rw [← (hi g).dist_eq, Homeomorph.apply_symm_apply]
        exact hz'
      exact mem_iUnion₂.mpr ⟨g,⟨w,hw,hz⟩,_,mem_cthickening_of_dist_le _ _ _ _ hw hu,
        (d.ρ g).apply_symm_apply _⟩
  refine ⟨fun x r => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (r / ε)
  exact (claim x n).of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall ((div_lt_iff₀ hε).mp hn).le)

end LiftedMetric

theorem lifted_proper : OnLifted (fun {_ _ X} _ _ _ _ => ProperSpace X) := by
  intro G M X _ _ _ _ _ _ _ _ _ m hm d hd
  exact LiftedMetric.properSpace d hd

theorem lifted_cocompact : OnLifted (fun d => CocompactDeck d.ρ) := by
  intro G M X _ _ _ _ _ _ _ _ _ m hm d hd
  exact d.compact_cover

end Niu
