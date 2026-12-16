module

public import Brunnian.Rounding.Coordinates

/-!
# Polar coordinates near the attaching circle

A point of the cylinder away from its axis is determined by the angular
coordinate, squared disk radius and signed height. The same formula is
used to invert chart maps and to lift ambient isotopies.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function KnotUnits Stereo Relative.Tube Relative.Fibers
open scoped ContDiff

variable {x z : V} {s t a u v : ℝ}

def polar (a t : ℝ) (x : V) := panel t (√a • x)
def angle (x : V) := (√(fstSq x))⁻¹ • foot x

theorem polar_plane (a t : ℝ) (x : V) : polar a t x ∈ plane 3 := panel_plane _ _

theorem angle_circle (h : 0 < fstSq x) : angle x ∈ sphere 1 := by
  refine ⟨plane_smul (foot_plane _) _,?_⟩
  change squareSum 0 2 ((√(fstSq x))⁻¹ • foot x) = 1
  rw [squareSum_smul,foot_sq,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem polar_sq (p : 0 < a) (h : x ∈ sphere 1) (t : ℝ) : fstSq (polar a t x) = a := by
  rw [polar,panel_sq,first_scale,← first_eq,h.2,mul_one,Real.sq_sqrt p.le]

theorem polar_height (a t : ℝ) (x : V) : polar a t x 2 = t := rfl

theorem angle_polar (p : 0 < a) (h : x ∈ sphere 1) (t : ℝ) :
    angle (polar a t x) = x := by
  rw [angle,polar_sq p h,polar,show foot (panel t (√a • x)) = √a • x from
    unpack2 (plane_smul h.1 _),inv_smul_smul₀ (Real.sqrt_pos.mpr p).ne']

theorem polar_angle (p : 0 < fstSq x) (h : x ∈ plane 3) :
    polar (fstSq x) (x 2) (angle x) = x := by
  rw [polar,angle,smul_inv_smul₀ (Real.sqrt_pos.mpr p).ne',panel_here h]

theorem angle_smooth {A : Region} (p : ∀ x ∈ A, 0 < fstSq x) : SmoothOn angle A := by
  have a := (SmoothOn.const (s := A) 1).div
    ((SmoothOn.of_contDiff first_sm).sqrt p) (fun _ h => Real.sqrt_pos.mpr (p _ h))
  have sm : ContDiff ℝ ∞ (fun z : ℝ × V => z.1 • z.2) := by fun_prop
  exact (smooth_eval sm (a.combine (.of_contDiff smooth_foot))).congr
    (fun _ _ => by simp [angle])

theorem polar_smooth {A : Region} {a t : V → ℝ}
    (ha : SmoothOn a A) (ht : SmoothOn t A) (hp : ∀ x ∈ A, 0 < a x)
    (p : ∀ x ∈ A, 0 < fstSq x) : SmoothOn (fun x => polar (a x) (t x) (angle x)) A := by
  have sm : ContDiff ℝ ∞ (fun z : ℝ × V => z.1 • z.2) := by fun_prop
  exact smooth_eval smooth_panel
    (ht.combine (smooth_eval sm ((ha.sqrt hp).combine (angle_smooth p))))

def radius (u v : ℝ) := 1 + (u+v)/2
def axial (s u v : ℝ) := s*(1+(u-v)/2)
def place (s u v : ℝ) (x : V) := polar (radius u v) (axial s u v) x

theorem radius_eq (s : ℝ) (x : V) :
    radius (acrossGap s x) (alongGap s x) = fstSq x := by
  unfold radius acrossGap alongGap; ring

theorem axial_eq (hs : s^2 = 1) (x : V) :
    axial s (acrossGap s x) (alongGap s x) = x 2 := by
  unfold axial acrossGap alongGap
  linear_combination x 2 * hs

theorem place_here (hs : s^2 = 1) (p : 0 < fstSq x) (hx : x ∈ plane 3) :
    place s (acrossGap s x) (alongGap s x) (angle x) = x := by
  rw [place,radius_eq,axial_eq hs,polar_angle p hx]

theorem place_plane (s u v : ℝ) (x : V) : place s u v x ∈ plane 3 := polar_plane _ _ _

theorem place_across (hs : s^2 = 1) (p : 0 < radius u v) (hx : x ∈ sphere 1) :
    acrossGap s (place s u v x) = u := by
  rw [acrossGap,place,polar_sq p hx,polar_height]
  unfold radius axial
  linear_combination (1+(u-v)/2) * hs

theorem place_along (hs : s^2 = 1) (p : 0 < radius u v) (hx : x ∈ sphere 1) :
    alongGap s (place s u v x) = v := by
  rw [alongGap,place,polar_sq p hx,polar_height]
  unfold radius axial
  linear_combination -(1+(u-v)/2) * hs

theorem place_cont : Continuous (fun y : (ℝ × ℝ) × V =>
    place s y.1.1 y.1.2 y.2) := by
  unfold place polar radius axial
  exact smooth_panel.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

end Brunnian.Bing.Bend
