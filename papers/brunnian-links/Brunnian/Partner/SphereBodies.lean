module

public import Brunnian.Partner.Stereographic

/-! # The coordinate spheres as connected smooth manifolds -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function
open scoped ContDiff
namespace SphericalCharts

variable {x : V} {n : ℕ} {A : Region}

def shift (a : ℝ) (x : V) : V := fun i => if i = 0 then x i + a else x i

theorem shift_smooth (a : ℝ) : ContDiff ℝ ∞ (shift a) := by
  apply contDiff_pi.mpr
  intro i
  unfold shift
  split_ifs <;> fun_prop

theorem shift_undo (a : ℝ) (x : V) : shift (-a) (shift a x) = x := by
  funext i
  by_cases h : i = 0 <;> simp [shift,h]

theorem shift_plane (hn : 1 ≤ n) (a : ℝ) (hx : x ∈ plane n) : shift a x ∈ plane n := by
  intro i hi
  simp [shift,show i ≠ 0 by omega,hx i hi]

theorem half_chart (hn : 1 ≤ n) (hA : IsOpen A) (_hx : x ∈ plane n ∩ A) :
    ModeledAt (plane n ∩ A) (half n) x := by
  let a := 1-x 0
  let O := {y : V | 0 < y 0}
  have ho : IsOpen O := isOpen_lt continuous_const (continuous_apply _)
  have hp : x ∈ shift a ⁻¹' O := show 0 < shift a x 0 by simp [shift,a]
  refine ⟨_,O ∩ shift (-a) ⁻¹' A,ho.preimage (shift_smooth a).continuous,
    ho.inter (hA.preimage (shift_smooth _).continuous),hp,shift a,
    ⟨?_,.of_contDiff (shift_smooth _),shift (-a),fun y _ => shift_undo a y,
      .of_contDiff (shift_smooth _)⟩,?_⟩
  · intro y hy
    exact ⟨⟨shift_plane hn _ hy.1.1,le_of_lt hy.2⟩,hy.2,
      show shift (-a) (shift a y) ∈ A by rw [shift_undo]; exact hy.1.2⟩
  · intro y hy
    have e : shift a (shift (-a) y) = y := by simpa using shift_undo (-a) y
    exact ⟨_,⟨⟨shift_plane hn (-a) hy.1.1,hy.2.2⟩,
      show shift a (shift (-a) y) ∈ O by rw [e]; exact hy.2.1⟩,e⟩

theorem of_inside (hn : 1 ≤ n) (hm : n ≤ 10) (hA : inside n A = A) :
    ManifoldDim n A := by
  refine ⟨hn,hm,fun x hx => ?_⟩
  obtain ⟨_,U,W,hu,hw,hxU,f,hf⟩ := hA.ge hx
  obtain ⟨O,B,ho,hb,hxO,he⟩ := hf.modeledAt ⟨hx,hxU⟩
    (half_chart hn hw (hf.maps ⟨hx,hxU⟩))
  exact ⟨U ∩ O,B,hu.inter ho,hb,⟨hxU,hxO⟩,by rw [← inter_assoc]; exact he⟩

theorem path_plane (n : ℕ) : IsPathConnected (plane n) := by
  have h : StarConvex ℝ (0 : V) (plane n) := by
    intro x hx a b _ _ _
    rw [smul_zero,zero_add]
    exact plane_smul hx _
  exact h.isPathConnected (fun _ _ => rfl)

theorem path_disk (n : ℕ) : IsPathConnected (disk n) := by
  have h : StarConvex ℝ (0 : V) (disk n) := by
    intro x hx a b ha hb hab
    rw [smul_zero,zero_add]
    refine ⟨plane_smul hx.1 _,?_⟩
    rw [squareSum_smul]
    exact (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)).trans (by nlinarith)
  exact h.isPathConnected ⟨fun _ _ => rfl,by simp [squareSum]⟩

theorem path_patch (m : Fin 10) {a : ℝ} (ha : a^2 = 1) :
    IsPathConnected (sphere m.val ∩ patch m a) := by
  have e : lift m a '' plane m.val = sphere m.val ∩ patch m a :=
    Subset.antisymm (lift_maps m ha).image_subset
      (fun _ h => ⟨_,project_maps m a h,lift_project ha h⟩)
  rw [← e]
  exact (path_plane _).image (smooth_lift _ _).continuous

theorem path_sphere (hn : 1 ≤ n) (hm : n < 10) : IsPathConnected (sphere n) := by
  let m : Fin 10 := ⟨n,hm⟩
  have e : sphere n = sphere m.val ∩ patch m 1 ∪ sphere m.val ∩ patch m (-1) := by
    ext x
    exact ⟨fun hx => (select_patch m x).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩),
      fun h => h.elim And.left And.left⟩
  let p : V := fun i => if i = 0 then 1 else 0
  have hp : p ∈ sphere m.val := by
    refine ⟨fun i hi => by simp [p,show i ≠ 0 by simp [m] at hi; omega],?_⟩
    have he : squareSum 0 (m.val+1) p = ∑ i : Fin 10, if i = 0 then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = 0
      · subst i; simp [p]
      · simp [p,h]
    rw [he]
    simp
  have hm' : m ≠ 0 := by intro h; have e : n = 0 := congrArg Fin.val h; omega
  rw [e]
  exact (path_patch m (a := 1) (by norm_num)).union
    (path_patch m (a := -1) (by norm_num))
    ⟨p,⟨hp,by simp [patch,p,hm']⟩,hp,by simp [patch,p,hm']⟩

end SphericalCharts

theorem body_of_path {n : ℕ} {X : Region} (h : ManifoldDim n X) (pc : IsPathConnected X) :
    ∃ B : Body n, B.pts = X := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  obtain ⟨x,hx⟩ := pc.nonempty
  exact ⟨⟨X,⟨x,hx⟩,h⟩,rfl⟩

theorem sphere_body {n : ℕ} (hn : 1 ≤ n) (hm : n < 10) :
    ∃ B : Body n, B.pts = sphere n ∧ B.Closed := by
  have e := SphericalCharts.interior_sphere hm
  obtain ⟨B,hB⟩ := body_of_path (SphericalCharts.of_inside hn hm.le e)
    (SphericalCharts.path_sphere hn hm)
  exact ⟨B,hB,by rw [Body.Compact,hB]; exact Relative.compact_sphere _,
    by rw [hB,edge,e,sdiff_self]⟩

theorem standard_circle : ∃ C : Body 1, C.pts = sphere 1 := by
  obtain ⟨C,h,_⟩ := sphere_body (n := 1) (by decide) (by decide)
  exact ⟨C,h⟩

end Brunnian

