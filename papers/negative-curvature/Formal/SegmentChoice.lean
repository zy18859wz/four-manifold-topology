module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

open Filter Topology
variable {X : Type} [MetricSpace X] [ProperSpace X]

/-- Any limiting point of the interpolants has the two prescribed distances.
Properness gives a convergent subsequence if continuity were to fail. -/
theorem continuous_of_ratio (hu : UniqueRatio X) (f : unitInterval × X × X → X)
    (hstart : ∀ p, dist p.2.1 (f p) = dist p.2.1 p.2.2 * (p.1 : ℝ))
    (hbetween : ∀ p, dist p.2.1 (f p) + dist (f p) p.2.2 = dist p.2.1 p.2.2) :
    Continuous f := by
  apply continuous_iff_seqContinuous.mpr
  intro u p hp
  have hx := hp.snd_nhds.fst_nhds
  have hy := hp.snd_nhds.snd_nhds
  have ht := tendsto_subtype_rng.mp hp.fst_nhds
  obtain ⟨R,hR⟩ := (((hx.dist hy).mul ht).add (hx.dist (tendsto_const_nhds
    (x := p.2.1)))).bddAbove_range
  have hb (n : ℕ) : (f ∘ u) n ∈ Metric.closedBall p.2.1 R := by
    refine Metric.mem_closedBall.mpr ((dist_triangle _ (u n).2.1 _).trans ?_)
    rw [Function.comp_apply,dist_comm _ (u n).2.1,hstart]
    exact hR (Set.mem_range_self n)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hbad
  have hc := (isCompact_closedBall p.2.1 R).inter_right
    (Metric.isOpen_ball (x := f p) (ε := ε)).isClosed_compl
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hc.tendsto_subseq'
    ((Eventually.of_forall hb).and_frequently (not_eventually.mp hbad))
  have h₁ := hx.comp hφ.tendsto_atTop
  have h₂ := hy.comp hφ.tendsto_atTop
  have h₃ := ht.comp hφ.tendsto_atTop
  have he : z = f p := by
    apply hu p.2.1 p.2.2 z (f p) _ (hbetween p)
    · rw [hstart]
      exact tendsto_nhds_unique_of_eventuallyEq (h₁.dist hlim) ((h₁.dist h₂).mul h₃)
        (Eventually.of_forall fun n => hstart (u (φ n)))
    · exact tendsto_nhds_unique_of_eventuallyEq ((h₁.dist hlim).add (hlim.dist h₂))
        (h₁.dist h₂) (Eventually.of_forall fun n => hbetween (u (φ n)))
  exact hz.2 (he.symm ▸ Metric.mem_ball_self hε)

/-- No joint choice of parametrizations or equivariance is required as input. -/
theorem interpolation_of_ratio {G : Type} [Group G] (ρ : G →* (X ≃ₜ X))
    (hs : ∀ x y : X, ∃ c : unitInterval → X, c 0 = x ∧ c 1 = y ∧
      ∀ s t, dist (c s) (c t) = dist x y * |(s:ℝ) - t|)
    (hu : UniqueRatio X) (hi : ∀ g, Isometry (ρ g)) : Nonempty (Interpolation ρ) := by
  choose c hc₀ hc₁ hc using hs
  have hstart (t : unitInterval) (x y : X) :
      dist x (c x y t) = dist x y * (t : ℝ) := by
    simpa only [hc₀,show (0 : unitInterval).val = 0 from rfl,
      zero_sub,abs_neg,abs_of_nonneg t.property.1]
      using hc x y 0 t
  have hbetween (t : unitInterval) (x y : X) :
      dist x (c x y t) + dist (c x y t) y = dist x y := by
    have hh := hc x y 1 t
    rw [hc₁,dist_comm,show (1 : unitInterval).val = 1 from rfl,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)] at hh
    rw [hstart,hh]
    ring
  refine ⟨fun t x y => c x y t,continuous_of_ratio hu _ (fun p => hstart p.1 p.2.1 p.2.2)
    (fun p => hbetween p.1 p.2.1 p.2.2),hc₀,hc₁,?_,fun s t x y => hc x y s t⟩
  intro g t x y
  apply hu _ _ _ _ (hbetween t (ρ g x) (ρ g y))
  · simp only [(hi g).dist_eq,hbetween]
  · rw [hstart,(hi g).dist_eq,(hi g).dist_eq,hstart]

end Niu
