import SurfaceConcordance.BandCutoff
import Mathlib.Analysis.Calculus.SmoothSeries

/-! A smooth height series with infinitely many prescribed constant
plateaux in a single transverse coordinate of the annular neighbourhood. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set Filter
open scoped ContDiff
set_option maxHeartbeats 600000

def zone (a : ℝ) := Ioo (2*a/3) (4*a/3)
def flat (a : ℝ) := Ioo (7*a/8) (9*a/8)

theorem inside (a : ℝ) (h : 0 < a) : a ∈ flat a ∧ flat a ⊆ zone a := by
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rintro x ⟨u,v⟩
  exact ⟨by linarith,by linarith⟩

theorem falling (a : ℕ → ℝ) (pos : ∀ n, 0 < a n)
    (step : ∀ n, a (n+1) < a n/2) : StrictAnti a :=
  strictAnti_nat_of_succ_lt fun n => by linarith [pos n,step n]

theorem zones_disjoint (a : ℕ → ℝ) (pos : ∀ n, 0 < a n)
    (step : ∀ n, a (n+1) < a n/2) : Pairwise (fun i j => Disjoint (zone (a i)) (zone (a j))) := by
  have key {i j : ℕ} (h : i < j) : Disjoint (zone (a i)) (zone (a j)) := by
    have w := (falling a pos step).antitone (show i+1 ≤ j from h)
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.1,hy.2,step i]
  intro i j h
  exact (lt_or_gt_of_ne h).elim key (fun h => (key h).symm)

/-- Index n corresponds to the manuscript's positive integer n+1. -/
def center (n : ℕ) := (1/4:ℝ)^(n+1)
theorem center_pos (n : ℕ) : 0 < center n := by unfold center; positivity
theorem center_step (n : ℕ) : center (n+1) < center n / 2 := by
  have eq : center (n+1) = center n * (1/4:ℝ) := pow_succ _ _
  rw [eq]
  linarith [center_pos n]
theorem center_small (n : ℕ) : center n ≤ 1/4 :=
  (falling center center_pos center_step).antitone (Nat.zero_le n) |>.trans (by norm_num [center])

def bump (n : ℕ) (x : ℝ) : ℝ := Band.cutoff (8*(x-center n)/center n)
theorem bump_smooth (n : ℕ) : ContDiff ℝ ∞ (bump n) :=
  Band.cutoff_smooth.comp (by fun_prop)
theorem bump_one (n : ℕ) {x : ℝ} (hx : x ∈ flat (center n)) : bump n x = 1 := by
  apply Band.cutoff_flat
  exact ⟨(le_div_iff₀ (center_pos n)).mpr (by linarith [hx.1]),
    (div_le_iff₀ (center_pos n)).mpr (by linarith [hx.2])⟩

theorem bump_zero (n : ℕ) {x : ℝ} (hx : x ∉ zone (center n)) : bump n x = 0 := by
  apply Band.cutoff_supported
  rw [le_abs]
  by_cases h : 2*center n/3 < x
  · have h' : 4*center n/3 ≤ x := le_of_not_gt (fun e => hx ⟨h,e⟩)
    exact Or.inl ((le_div_iff₀ (center_pos n)).mpr (by linarith [center_pos n]))
  · have h2 : 8*(x-center n)/center n ≤ -2 := (div_le_iff₀ (center_pos n)).mpr (by linarith [center_pos n])
    right
    linarith

theorem bump_compact (n : ℕ) : HasCompactSupport (bump n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=2*center n/3) (b:=4*center n/3))
  intro x hx
  exact Ioo_subset_Icc_self (by_contra fun h => hx (bump_zero n h))

theorem sized (n : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ r : ℝ, 0 < r → r ≤ t →
    ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (r • bump n) x‖ < (1/2:ℝ)^n := by
  obtain ⟨M,hM,hb⟩ := (bump_compact n).exists_bound_iteratedFDeriv (bump_smooth n) n
  refine ⟨(1/2:ℝ)^n/(M+1),by positivity,?_⟩
  intro r hr ht k hk x
  rw [iteratedFDeriv_const_smul_apply, norm_smul,Real.norm_of_nonneg hr.le]
  · calc
      _ ≤ r*M := mul_le_mul_of_nonneg_left (hb k hk x) hr.le
      _ < r*(M+1) := by linarith
      _ ≤ _ := (le_div_iff₀ (by linarith : 0 < M + 1)).mp ht
  · exact (bump_smooth n).contDiffAt.of_le (mod_cast le_top)

def height : ℕ → ℝ
  | 0 => min (1/8) (sized 0).choose
  | n+1 => min (height n /3) (sized (n+1)).choose

theorem height_pos (n : ℕ) : 0 < height n := by
  induction n with
  | zero => exact lt_min (by norm_num) (sized 0).choose_spec.1
  | succ n ih => exact lt_min (by positivity) (sized (n+1)).choose_spec.1

theorem height_step (n : ℕ) : height (n+1) < height n / 2 := by
  rw [height]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith [height_pos n])

theorem height_bound (n : ℕ) : height n ≤ 1/8 :=
  (falling height height_pos height_step).antitone (Nat.zero_le n) |>.trans (min_le_left _ _)

theorem derivative_bound (n k : ℕ) (hk : k ≤ n) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (height n • bump n) x‖ < (1/2:ℝ)^n := by
  refine (sized n).choose_spec.2 _ (height_pos n) ?_ _ hk x
  cases n <;> rw [height] <;> exact min_le_right _ _

def profile (x : ℝ) := ∑' n, (height n • bump n) x

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  refine contDiff_tsum_of_eventually (v:=fun _ n => (1/2:ℝ)^n)
    (fun k => (bump_smooth k).const_smul (height k))
    (fun _ _ => summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  intro k _
  rw [Nat.cofinite_eq_atTop]
  exact eventually_atTop.2 ⟨k,fun n hn x => (derivative_bound n k hn x).le⟩

theorem profile_single (n : ℕ) {x : ℝ} (h : x ∈ zone (center n)) :
    profile x = height n * bump n x := by
  unfold profile
  rw [tsum_eq_single n]
  · rfl
  intro m e
  have hx := Set.disjoint_left.mp (zones_disjoint center center_pos center_step e.symm) h
  simp [bump_zero m hx]

theorem profile_flat (n : ℕ) {x : ℝ} (h : x ∈ flat (center n)) : profile x = height n := by
  rw [profile_single n ((inside _ (center_pos n)).2 h),bump_one n h,mul_one]

theorem profile_off {x : ℝ} (h : ∀ n, x ∉ zone (center n)) : profile x = 0 := by
  simp [profile,fun n => bump_zero n (h n)]

theorem profile_bounds (x : ℝ) : profile x ∈ Icc 0 (height 0) := by
  by_cases h : ∃ n, x ∈ zone (center n)
  · obtain ⟨n,h⟩ := h
    rw [profile_single n h]
    have b : bump n x ∈ Icc 0 1 := Band.cutoff_range _
    exact ⟨mul_nonneg (height_pos n).le b.1,
      (mul_le_of_le_one_right (height_pos n).le b.2).trans
        ((falling height height_pos height_step).antitone (Nat.zero_le n))⟩
  push Not at h
  rw [profile_off h]
  exact left_mem_Icc.mpr (height_pos 0).le

theorem profile_vanish {x : ℝ} (h : x ∉ Ioo 0 (1/2:ℝ)) : profile x = 0 := by
  apply profile_off
  intro n hx
  exact h ⟨by linarith [hx.1,center_pos n],by linarith [hx.2,center_small n]⟩

end SurfaceConcordance.GraphBuild

