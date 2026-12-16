module

public import Brunnian.Partner.Ball
public import Brunnian.Units.Stereo

/-! # Stereographic charts of the coordinate spheres -/

@[expose] public section
noncomputable section
namespace Brunnian.SphericalCharts

open Set Function KnotUnits.Stereo
open scoped ContDiff

def scale (m : Fin 10) (x : V) := squareSum 0 m.val x
def patch (m : Fin 10) (a : ℝ) := {x : V | 0 < 1 + a * x m}
def project (m : Fin 10) (a : ℝ) (x : V) : V :=
  fun i => if i = m then 0 else x i / (1+a*x m)
def lift (m : Fin 10) (a : ℝ) (x : V) : V :=
  fun i => if i = m then a * ht (scale m x) else amp (scale m x) * x i

variable {m : Fin 10} {x : V} {a : ℝ}

theorem pos (m : Fin 10) (x : V) : 0 ≤ scale m x := HalfCharts.nonneg _ _

theorem split_sum (m : Fin 10) (x : V) :
    squareSum 0 (m.val + 1) x = scale m x + x m ^ 2 := by
  have e : x m ^ 2 = ∑ i : Fin 10, if i = m then x m ^ 2 else 0 := by simp
  unfold scale squareSum
  rw [e,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i.val m.val with h | h | h
  · simp [h,show i.val < m.val+1 by omega,show i ≠ m by omega]
  · have e := Fin.ext h
    subst i
    simp
  · simp [show ¬ i.val < m.val by omega,show ¬ i.val < m.val+1 by omega,show i ≠ m by omega]

theorem scale_project (m : Fin 10) (a : ℝ) (x : V) :
    scale m (project m a x) = scale m x / (1+a*x m)^2 := by
  unfold scale squareSum
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < m.val
  · simp [project,show i ≠ m by omega,h,mul_pow,inv_pow,div_eq_mul_inv]
  · simp [h]

theorem scale_lift (m : Fin 10) (a : ℝ) (x : V) :
    scale m (lift m a x) = amp (scale m x)^2 * scale m x := by
  unfold scale squareSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < m.val
  · simp [lift,show i ≠ m by omega,h,mul_pow,scale,squareSum]
  · simp [h]

theorem patch_open (m : Fin 10) (a : ℝ) : IsOpen (patch m a) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_apply _)))

theorem smooth_project (m : Fin 10) (a : ℝ) : SmoothOn (project m a) (patch m a) := by
  have h : ContDiffOn ℝ ∞ (project m a) (patch m a) := by
    apply contDiffOn_pi.mpr
    intro i
    unfold project
    split_ifs
    · exact contDiffOn_const
    · apply ContDiffOn.div (by fun_prop) (by fun_prop)
      exact fun x hx => (show 0 < 1+a*x m from hx).ne'
  exact fun _ hx => ⟨_,patch_open _ _,hx,_,h,fun _ _ => rfl⟩

theorem smooth_lift (m : Fin 10) (a : ℝ) : ContDiff ℝ ∞ (lift m a) := by
  obtain ⟨ha,ht⟩ := smooth_rad (show ContDiff ℝ ∞ (scale m) from Relative.smooth_sum _ _) (pos m)
  apply contDiff_pi.mpr
  intro i
  unfold lift
  split_ifs
  · exact contDiff_const.mul ht
  · exact ha.mul (by fun_prop)

theorem project_maps (m : Fin 10) (a : ℝ) :
    MapsTo (project m a) (sphere m.val ∩ patch m a) (plane m.val) := by
  intro x hx i hi
  by_cases h : i = m
  · simp [project,h]
  · simp [project,h,hx.1.1 i (by omega)]

theorem lift_den (m : Fin 10) (ha : a^2 = 1) (x : V) :
    1 + a * lift m a x m = amp (scale m x) := by
  simp only [lift,↓reduceIte,← mul_assoc,← sq,ha,one_mul]
  exact amp_eq (pos _ _)

theorem lift_maps (m : Fin 10) (ha : a^2 = 1) :
    MapsTo (lift m a) (plane m.val) (sphere m.val ∩ patch m a) := by
  intro x hx
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simp [lift,show i ≠ m by omega,hx i (by omega)]
  · rw [split_sum,scale_lift]
    have e : lift m a x m = a * ht (scale m x) := by simp [lift]
    rw [e,mul_pow,ha,one_mul,radius (pos _ _)]
  · change 0 < 1+a*lift m a x m
    rw [lift_den m ha]
    exact amp_pos (pos _ _)

theorem project_lift (ha : a^2 = 1) (hx : x ∈ plane m.val) :
    project m a (lift m a x) = x := by
  funext i
  by_cases hi : i = m
  · simp [project,hi,hx m le_rfl]
  · have e : lift m a x i = amp (scale m x) * x i := by simp [lift,hi]
    simp only [project,hi,↓reduceIte,lift_den m ha x,e]
    exact mul_div_cancel_left₀ _ (amp_pos (pos _ _)).ne'

theorem amp_project (ha : a^2 = 1) (hx : x ∈ sphere m.val ∩ patch m a) :
    amp (scale m (project m a x)) = 1 + a*x m := by
  have h := hx.1.2
  rw [split_sum] at h
  have hn : 0 < 1 + a*x m := hx.2
  have hp : 0 < 1 + scale m (project m a x) := add_pos_of_pos_of_nonneg one_pos (pos _ _)
  rw [amp,div_eq_iff hp.ne',scale_project]
  field_simp
  linear_combination -h - (x m)^2 * ha

theorem lift_project (ha : a^2 = 1) (hx : x ∈ sphere m.val ∩ patch m a) :
    lift m a (project m a x) = x := by
  have he := amp_project ha hx
  have hn : 0 < 1 + a*x m := hx.2
  funext i
  by_cases hi : i = m
  · subst i
    have eq := (amp_eq (pos m (project m a x))).trans he
    have h : ht (scale m (project m a x)) = a*x m := by linarith
    simp only [lift,↓reduceIte,h,← mul_assoc,← sq,ha,one_mul]
  · simp only [lift,hi,↓reduceIte,he]
    simp [project,hi,mul_div_cancel₀ _ hn.ne']

theorem chart (m : Fin 10) (ha : a^2 = 1) :
    IsDiff (project m a) (sphere m.val ∩ patch m a) (plane m.val) :=
  ⟨⟨project_maps _ _,(smooth_project _ _).mono inter_subset_right,lift m a,
      fun _ hx => lift_project ha hx,.of_contDiff (smooth_lift _ _)⟩,
    fun _ hy => ⟨_,lift_maps m ha hy,project_lift ha hy⟩⟩

theorem select_patch (m : Fin 10) (x : V) :
    x ∈ patch m 1 ∨ x ∈ patch m (-1) := by
  change 0 < 1+1*x m ∨ 0 < 1+(-1)*x m
  by_cases h : 0 ≤ x m
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem interior_sphere {n : ℕ} (hn : n < 10) : inside n (sphere n) = sphere n := by
  apply Subset.antisymm inside_subset
  intro x hx
  let m : Fin 10 := ⟨n,hn⟩
  obtain ⟨a,ha,hp⟩ : ∃ a, a^2 = (1:ℝ) ∧ x ∈ patch m a := by
    rcases select_patch m x with h | h
    · exact ⟨1,by norm_num,h⟩
    · exact ⟨-1,by norm_num,h⟩
  refine ⟨hx,_,univ,patch_open m a,isOpen_univ,hp,?_⟩
  rw [inter_univ]
  exact ⟨_,chart m ha⟩

end Brunnian.SphericalCharts

