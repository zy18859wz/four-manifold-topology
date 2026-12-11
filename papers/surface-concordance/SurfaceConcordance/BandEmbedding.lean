import SurfaceConcordance.BandCutoff

/-! Compact projected slices of the band coordinate model and a smooth
monotone choice of time which is stationary in both endpoint collars. -/

noncomputable section
namespace SurfaceConcordance.Band
open Topology
open scoped ContDiff

theorem quotientHausdorff : T2Space (Quotient chartSetoid) := by
  have hq : IsOpenQuotientMap project :=
    {surjective := Quotient.mk_surjective, continuous := project_isCoveringMap.continuous, isOpenMap := project_isCoveringMap.isOpenMap}
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have heq : {p : Chart × Chart | project p.1 = project p.2} =
      {p : Chart × Chart | p.2 = p.1} ∪ {p : Chart × Chart | p.2 = deck p.1} :=
    Set.ext fun p => project_eq _ _
  rw [heq]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (by unfold deck; fun_prop))

abbrev Annulus := UnitAddCircle × Set.Icc (-3 : ℝ) 3

def slice (r ε L : ℝ) (p : Annulus) : Quotient chartSetoid :=
  project (liftMove cutoff r ε L (p.1,p.2))

/-- On the actual compact annulus every nonexceptional projected slice is
a closed topological embedding. -/
theorem slice_isClosedEmbedding {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) {L : ℝ}
    (hL : L ≠ 1 / 2) : IsClosedEmbedding (slice r ε L) := by
  let := quotientHausdorff
  have hι : Continuous (fun p : Annulus => ((p.1,(p.2 : ℝ)) : Cylinder)) := by fun_prop
  have hc : Continuous (slice r ε L) := project_isCoveringMap.continuous.comp
    ((liftMove_isEmbedding cutoff_smooth.continuous r ε L).continuous.comp hι)
  apply hc.isClosedEmbedding
  intro p q h
  have hi := project_liftMove_injective cutoff_even cutoff_at_zero hr he hL (a₁ := (p.1,(p.2:ℝ)))
    (a₂ := (q.1,(q.2:ℝ))) h
  exact Prod.ext (Prod.mk.inj hi).1 (Subtype.ext (Prod.mk.inj hi).2)

theorem slice_stationary_collar (r ε L : ℝ) (p : Annulus) (hs : 2 ≤ |(p.2:ℝ)|) :
    slice r ε L p = slice r ε 0 p := by
  unfold slice
  rw [liftMove_stationary (p := (p.1,(p.2:ℝ))) (cutoff_supported hs), liftMove_initial]

/-- Smooth lower endpoint clipping; identity from one quarter onwards. -/
def lowTime (L : ℝ) := L * Real.smoothTransition (8*L-1)

theorem lowTime_zero {L : ℝ} (h : L ≤ 1 / 8) : lowTime L = 0 := by
  simp [lowTime,Real.smoothTransition.zero_of_nonpos (by linarith : 8*L-1 ≤ 0)]

theorem lowTime_id {L : ℝ} (h : 1 / 4 ≤ L) : lowTime L = L := by
  simp [lowTime,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*L-1)]

theorem lowTime_nonneg (L : ℝ) : 0 ≤ lowTime L := by
  by_cases h : L ≤ 1 / 8
  · rw [lowTime_zero h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem lowTime_monotone : Monotone lowTime := by
  intro a b hab
  by_cases ha : a ≤ 1 / 8
  · rw [lowTime_zero ha]
    exact lowTime_nonneg _
  · exact mul_le_mul hab (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

def collaredTime (L : ℝ) := 1 - lowTime (1 - lowTime L)

theorem collaredTime_smooth : ContDiff ℝ ∞ collaredTime := by unfold collaredTime lowTime; fun_prop

theorem collaredTime_monotone : Monotone collaredTime := by
  intro a b hab
  exact sub_le_sub_left (lowTime_monotone (sub_le_sub_left (lowTime_monotone hab) _)) _

theorem collaredTime_initial {L : ℝ} (h : L ≤ 1/8) : collaredTime L = 0 := by
  simp [collaredTime,lowTime_zero h,lowTime_id (by norm_num : (1 : ℝ)/4 ≤ 1)]

theorem collaredTime_final {L : ℝ} (h : 7/8 ≤ L) : collaredTime L = 1 := by
  simp [collaredTime,lowTime_id (by linarith : 1/4 ≤ L), lowTime_zero (by linarith : 1-L ≤ 1/8)]

theorem collaredTime_middle {L : ℝ} (hl : 1/4 ≤ L) (hr : L ≤ 3/4) : collaredTime L = L := by
  simp [collaredTime,lowTime_id hl,lowTime_id (by linarith : 1/4 ≤ 1-L)]

theorem collaredTime_critical_iff (L : ℝ) : collaredTime L = 1 / 2 ↔ L = 1 / 2 := by
  constructor
  · intro h
    rcases le_or_gt (1 / 4) L with lo | lo
    · rcases le_or_gt L (3 / 4) with hi | hi
      · rwa [collaredTime_middle lo hi] at h
      · have := collaredTime_monotone hi.le
        rw [collaredTime_middle (by norm_num) le_rfl, h] at this
        norm_num at this
    · have := collaredTime_monotone lo.le
      rw [collaredTime_middle le_rfl (by norm_num), h] at this
      norm_num at this
  · rintro rfl
    exact collaredTime_middle (by norm_num) (by norm_num)

theorem collaredTime_mem {L : ℝ} (h : L ∈ Set.Icc (0 : ℝ) 1) : collaredTime L ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := collaredTime_monotone h.1
  have h₁ := collaredTime_monotone h.2
  rw [collaredTime_initial (by norm_num)] at h₀
  rw [collaredTime_final (L := 1) (by norm_num)] at h₁
  exact ⟨h₀,h₁⟩

theorem collared_slice_isClosedEmbedding {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) {L : ℝ}
    (hL : L ≠ 1 / 2) : IsClosedEmbedding (slice r ε (collaredTime L)) :=
  slice_isClosedEmbedding hr he (fun h => hL ((collaredTime_critical_iff L).mp h))

end SurfaceConcordance.Band
