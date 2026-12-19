module

public import Niu

@[expose] public section
noncomputable section
namespace Niu
open Filter Topology

/-- The part of E4 needed for extension. An auxiliary metrization of
the visual ball need not restrict to the Riemannian distance on X. -/
structure Visual (X Z : Type) [MetricSpace X] [MetricSpace Z] where
  ι : X → Z
  openEmb : IsOpenEmbedding ι
  dense : DenseRange ι
  bounded : ∀ z ∉ Set.range ι, ∀ (a b : ℕ → X) (D : ℝ),
    (∀ n, dist (a n) (b n) ≤ D) →
    Tendsto (ι ∘ a) atTop (𝓝 z) → Tendsto (ι ∘ b) atTop (𝓝 z)

namespace Visual
variable {X Z : Type} [MetricSpace X] [MetricSpace Z] (v : Visual X Z)

/-- Sequential control from E4 implies uniform control over *all* pairs
of interior points at a given bounded distance near a fixed ideal point. -/
theorem near {z : Z} (hz : z ∉ Set.range v.ι) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y ≤ D → dist (v.ι x) z < δ → dist (v.ι y) z < ε := by
  by_contra h
  push Not at h
  choose a b hd ha hb using
    (fun n : ℕ => h (1 / (n + 1 : ℝ)) (by positivity))
  have hlim : Tendsto (v.ι ∘ a) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (ha n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (v.bounded z hz a b D hd hlim) ε hε).exists
  exact (hb n).not_gt hn

open scoped Classical in
/-- Act in the interior and fix the entire complementary boundary. -/
def fill (F : X → X) (z : Z) : Z :=
  if h : z ∈ Set.range v.ι then v.ι (F h.choose) else z

@[simp] theorem fill_in (F : X → X) (x : X) : v.fill F (v.ι x) = v.ι (F x) := by
  have h : v.ι x ∈ Set.range v.ι := ⟨x,rfl⟩
  rw [fill, dite_eq_left h, v.openEmb.injective h.choose_spec]

theorem fill_out (F : X → X) {z : Z} (hz : z ∉ Set.range v.ι) : v.fill F z = z := by
  rw [fill, dite_eq_right hz]

theorem fill_left {F K : X → X} (h : Function.LeftInverse K F) :
    Function.LeftInverse (v.fill K) (v.fill F) := by
  intro z
  by_cases hz : z ∈ Set.range v.ι
  · obtain ⟨x,rfl⟩ := hz
    rw [fill_in, fill_in, h]
  · rw [fill_out _ _ hz, fill_out _ _ hz]

/-- Joint continuity allows arbitrary metric parameter spaces, including the unit interval.
Input sequences may alternate between interior and ideal points. -/
theorem joint {P : Type} [MetricSpace P] (F : P → X → X)
    (D : ℝ) (b : ∀ t x, dist x (F t x) ≤ D)
    (hc : Continuous (fun p : P × X => F p.1 p.2)) :
    Continuous (fun p : P × Z => v.fill (F p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,z⟩
  by_cases hz : z ∈ Set.range v.ι
  · obtain ⟨x,rfl⟩ := hz
    have ho := (IsOpenEmbedding.id (X := P)).prodMap v.openEmb
    apply (ho.continuousAt_iff (x := (t,x))).mp
    simp only [Function.comp_def, Prod.map, id_eq, fill_in]
    exact (v.openEmb.continuous.comp hc).continuousAt
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := v.near hz D hε
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    rintro ⟨s,u⟩ hu
    have hu' : dist u z < min δ ε :=
      lt_of_le_of_lt (le_max_right _ _) hu
    change dist (v.fill (F s) u) (v.fill (F t) z) < ε
    rw [fill_out _ _ hz]
    by_cases hu0 : u ∈ Set.range v.ι
    · obtain ⟨y,rfl⟩ := hu0
      rw [fill_in]
      exact h y _ (b s y) (lt_of_lt_of_le hu' (min_le_left _ _))
    · rw [fill_out _ _ hu0]
      exact lt_of_lt_of_le hu' (min_le_right _ _)

theorem inverse_bound {F : X ≃ₜ X} {D : ℝ}
    (b : ∀ x, dist x (F x) ≤ D) (y : X) : dist y (F.symm y) ≤ D := by
  rw [dist_comm]
  simpa using b (F.symm y)

end Visual

end Niu
