module

public import Formal.Frame

@[expose] public section
noncomputable section
namespace Niu

/-- Translate the *pair* of points after evaluating the map. Nothing about
an intermediate commutator with the unit shift is needed. -/
theorem translate_pair (D : ℝ) (z w : Strip) (h : ‖w - z‖ ≤ D) :
    ∃ n : ℤ, z.1+n ∈ Set.Icc (0:ℝ) 1 ∧ w.1+n ∈ Set.Icc (-D) (1+D) := by
  have ha : |w.1-z.1| ≤ D := by
    rw [Prod.norm_def] at h
    exact (le_max_left _ _).trans h
  have hf : z.1 + ((-⌊z.1⌋:ℤ):ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    rw [Int.cast_neg,← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨-⌊z.1⌋,hf,?_⟩
  obtain ⟨hd,hu⟩ := abs_le.mp ha
  exact ⟨by linarith [hf.1],by linarith [hf.2]⟩

namespace Frame
variable {G M X : Type} [Group G] [TopologicalSpace M] [MetricSpace X]
    {d : Deck G M X} {g : G} (a : Frame d g)

theorem shift_dist (hi : ∀ x, Isometry (d.ρ x)) (x : G) (n : ℤ) (z w : Strip) :
    dist (a.chart x (z.1+n,z.2)) (a.chart x (w.1+n,w.2)) =
    dist (a.chart x z) (a.chart x w) := by
  simp only [chart_apply,a.periodic,(hi _).dist_eq]

theorem slab (hi : ∀ x, Isometry (d.ρ x)) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : G) (z w : Strip), ‖z.2‖ ≤ 1 → ‖w.2‖ ≤ 1 → ‖w-z‖ ≤ D →
      dist (a.chart x z) (a.chart x w) ≤ C := by
  let K := Set.Icc (-D) (1+D) ×ˢ Metric.closedBall (0:Euc3) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp (hK.image a.τ.continuous).isBounded
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x z w hz hw hd
  obtain ⟨n,hz',hw'⟩ := translate_pair D z w hd
  have hD := (norm_nonneg _).trans hd
  rw [← a.shift_dist hi x n, chart_apply, chart_apply, (hi x).dist_eq]
  refine le_trans (hC ?_ ?_) (le_max_right _ _)
  · refine ⟨_,⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · linarith [hz'.1]
    · linarith [hz'.2]
    · rwa [Metric.mem_closedBall,dist_zero_right]
  · exact ⟨_,⟨hw',by rwa [Metric.mem_closedBall,dist_zero_right]⟩,rfl⟩

end Frame
end Niu
