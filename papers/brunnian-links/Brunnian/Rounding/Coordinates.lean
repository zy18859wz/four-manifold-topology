module

public import Brunnian.Bing.Corners
public import Brunnian.Disk.Radius

/-!
# Disk and axial coordinates of the handle

The signed axial coordinate s t increases toward the chosen end.
Put a=ρ−1, b=1−s t with ρ the squared disk radius. Then u=a−b,
v=a+b and v≤|u| describes the union of two closed half-spaces.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function KnotUnits Stereo Relative.Tube Relative.Fibers
open scoped ContDiff

variable {x z : V} {s t : ℝ}

theorem panel_plane (t : ℝ) (x : V) : panel t x ∈ plane 3 := by
  intro i hi
  unfold panel pt
  split_ifs <;> first | rfl | omega

theorem foot_plane (x : V) : foot x ∈ plane 2 := by
  intro i hi
  unfold foot pt
  split_ifs <;> first | rfl | omega

theorem panel_here (hx : x ∈ plane 3) : panel (x 2) (foot x) = x := unpack3 hx

theorem foot_sq (x : V) : squareSum 0 2 (foot x) = fstSq x := by rw [squareSum02]; rfl

theorem panel_sq (t : ℝ) (x : V) : fstSq (panel t x) = fstSq x := rfl

theorem foot_disk (h : fstSq x ≤ 1) : foot x ∈ disk 2 :=
  ⟨foot_plane _,(foot_sq _).le.trans h⟩

theorem panel_in (hx : x ∈ plane 3) (e : x 2 = t) : panel t x = x := by
  rw [← e]; exact unpack3 hx

theorem bar_iff :
    x ∈ bar ↔ x ∈ plane 3 ∧ fstSq x ≤ 1 ∧ x 2 ∈ Icc (-1:ℝ) 1 := by
  constructor
  · rintro ⟨t,ht,p,hp,rfl⟩
    exact ⟨panel_plane _ _,(first_eq (x := p)).ge.trans hp.2,ht⟩
  · rintro ⟨hx,p,q⟩
    exact ⟨_,q,_,foot_disk p,panel_here hx⟩

theorem lateral_iff :
    x ∈ lateral ↔ x ∈ plane 3 ∧ fstSq x = 1 ∧ x 2 ∈ Icc (-1:ℝ) 1 := by
  constructor
  · rintro ⟨t,ht,p,hp,rfl⟩
    exact ⟨panel_plane _ _,(first_eq (x := p)).symm.trans hp.2,ht⟩
  · rintro ⟨hx,p,q⟩
    exact ⟨_,q,_,⟨foot_plane _,(foot_sq _).trans p⟩,panel_here hx⟩

theorem panel_disk :
    x ∈ panel s '' disk 2 ↔ x ∈ plane 3 ∧ fstSq x ≤ 1 ∧ x 2 = s := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨panel_plane _ _,(first_eq (x := p)).ge.trans hp.2,rfl⟩
  · rintro ⟨hx,p,q⟩
    exact ⟨_,foot_disk p,q ▸ panel_here hx⟩

theorem panel_open :
    x ∈ panel s '' openDisk ↔ x ∈ plane 3 ∧ fstSq x < 1 ∧ x 2 = s := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨panel_plane _ _,(first_eq (x := p)).ge.trans_lt hp.2,rfl⟩
  · rintro ⟨hx,p,q⟩
    exact ⟨_,⟨foot_disk p.le,(foot_sq _).trans_lt p⟩,q ▸ panel_here hx⟩

theorem panel_circle :
    x ∈ panel s '' sphere 1 ↔ x ∈ plane 3 ∧ fstSq x = 1 ∧ x 2 = s := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨panel_plane _ _,(first_eq (x := p)).symm.trans hp.2,rfl⟩
  · rintro ⟨hx,p,q⟩
    exact ⟨_,⟨foot_plane _,(foot_sq _).trans p⟩,q ▸ panel_here hx⟩

theorem panel_smooth (s : ℝ) : ContDiff ℝ ∞ (panel s) :=
  smooth_panel.comp (contDiff_const.prodMk contDiff_id)

theorem compact_panel (s : ℝ) : IsCompact (panel s '' disk 2) :=
  (Relative.compact_disk 2).image (panel_smooth _).continuous

theorem compact_rim (s : ℝ) : IsCompact (panel s '' sphere 1) :=
  (Relative.compact_sphere 1).image (panel_smooth _).continuous

theorem panel_subset (hs : s^2 = 1) : panel s '' disk 2 ⊆ bar :=
  (panel_maps hs).image_subset

theorem signed_eq (hs : s^2 = 1) : s * t = 1 ↔ t = s := by
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> constructor <;> intro a <;> linarith

theorem signed_interval (hs : s^2 = 1) :
    t ∈ Icc (-1:ℝ) 1 ↔ -1 ≤ s*t ∧ s*t ≤ 1 := by
  rw [mem_Icc]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;>
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def acrossGap (s : ℝ) (z : V) := fstSq z + s * z 2 - 2
def alongGap (s : ℝ) (z : V) := fstSq z - s * z 2

theorem across_sm (s : ℝ) : ContDiff ℝ ∞ (acrossGap s) := by
  have h := first_sm
  unfold acrossGap
  fun_prop

theorem along_sm (s : ℝ) : ContDiff ℝ ∞ (alongGap s) := by
  have h := first_sm
  unfold alongGap
  fun_prop

theorem hull_test (s : ℝ) (z : V) :
    alongGap s z ≤ |acrossGap s z| ↔ fstSq z ≤ 1 ∨ 1 ≤ s*z 2 := by
  rw [le_abs]
  unfold alongGap acrossGap
  constructor <;> rintro (e|e)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem boundary_test (s : ℝ) (z : V) :
    alongGap s z = |acrossGap s z| ↔
      (1 ≤ fstSq z ∧ s*z 2 = 1) ∨ (fstSq z = 1 ∧ s*z 2 ≤ 1) := by
  unfold alongGap acrossGap
  rcases le_total 0 (fstSq z + s*z 2 - 2) with a|a
  · rw [abs_of_nonneg a]
    constructor
    · intro e; left; constructor <;> linarith
    · rintro (⟨p,q⟩|⟨p,q⟩) <;> linarith
  · rw [abs_of_nonpos a]
    constructor
    · intro e; right; constructor <;> linarith
    · rintro (⟨p,q⟩|⟨p,q⟩) <;> linarith

end Brunnian.Bing.Bend
