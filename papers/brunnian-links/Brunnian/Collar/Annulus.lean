module

public import Brunnian.Partner.Extend
public import Brunnian.Partner.Models

/-!
# The concentric annulus as a parametrized interval of seams

Only the boundary equation of the standard handle is needed for the
radial coordinate calculations. No topology of its fundamental group is
assumed here.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function Partner
open scoped ContDiff

abbrev annulus := band (1/2)
def depth (a : ℝ) (x : V) := 2*a*(1-rad x)
def scale (a s : ℝ) := 1-s/(2*a)

variable {x : V} {a s : ℝ}

theorem in_handle : x ∈ int4 handle ↔ x ∈ cylinder ∧ rad x < 1 := by
  have k := standard_shapes.handleFace
  constructor
  · intro hx
    have h := handle_iff.mp hx.1
    exact ⟨h.1,h.2.lt_of_ne (fun e => (k.ge (seam_iff.mpr ⟨h.1,e⟩)).2 hx)⟩
  rintro ⟨h,r⟩
  exact by_contra fun ne =>
    r.ne (seam_iff.mp (k.le ⟨handle_iff.mpr ⟨h,r.le⟩,ne⟩)).2

theorem in_annulus : x ∈ annulus ↔ x ∈ cylinder ∧ 1/2 ≤ rad x ∧ rad x ≤ 1 := by
  constructor
  · intro h
    have b := handle_iff.mp h.1
    refine ⟨b.1,le_of_not_gt fun a => h.2 ⟨dilate (1/2)⁻¹ x,
      in_handle.mpr ⟨dilate_cylinder _ b.1,?_⟩,dilate_inv (by norm_num) x⟩,b.2⟩
    rw [rad_dilate (by norm_num)]
    norm_num
    linarith
  · rintro ⟨c,h,k⟩
    refine ⟨handle_iff.mpr ⟨c,k⟩,?_⟩
    rintro ⟨y,hy,e⟩
    have u := (in_handle.mp hy).2
    rw [← e,rad_dilate (by norm_num)] at h
    linarith

theorem pos_rad (hx : x ∈ annulus) : 0 < rad x :=
  lt_of_lt_of_le (by norm_num) (in_annulus.mp hx).2.1

theorem angle (hx : x ∈ annulus) : direction x ∈ seam := by
  have p := pos_rad hx
  refine seam_iff.mpr ⟨dilate_cylinder _ (in_annulus.mp hx).1,?_⟩
  rw [direction,rad_dilate (inv_pos.mpr p).le,inv_mul_cancel₀ p.ne']

theorem depth_mem (ha : 0 < a) (hx : x ∈ annulus) : depth a x ∈ Icc 0 a := by
  obtain ⟨_,lo,hi⟩ := in_annulus.mp hx
  unfold depth
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hi),by nlinarith⟩

theorem scale_bounds (ha : 0 < a) (hs : s ∈ Icc 0 a) :
    1/2 ≤ scale a s ∧ scale a s ≤ 1 := by
  have le : s / (2*a) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [hs.2])
  exact ⟨by unfold scale; linarith,sub_le_self _ (div_nonneg hs.1 (by positivity))⟩

theorem at_scale (ha : 0 < a) (hs : s ∈ Icc 0 a) (hx : x ∈ seam) :
    dilate (scale a s) x ∈ annulus ∧ depth a (dilate (scale a s) x) = s ∧
      direction (dilate (scale a s) x) = x := by
  have b := scale_bounds ha hs
  have p : 0 < scale a s := lt_of_lt_of_le (by norm_num) b.1
  have e : rad (dilate (scale a s) x) = scale a s := by
    rw [rad_dilate p.le,(seam_iff.mp hx).2,mul_one]
  refine ⟨in_annulus.mpr ⟨dilate_cylinder _ (seam_iff.mp hx).1,by rw [e]; exact b⟩,?_,?_⟩
  · rw [depth,e,scale]
    field_simp
    ring
  rw [direction,e,inv_dilate p.ne']

theorem scale_depth (ha : 0 < a) (hx : x ∈ annulus) :
    dilate (scale a (depth a x)) (direction x) = x := by
  have e : scale a (depth a x) = rad x := by
    rw [scale,depth]
    field_simp
    ring
  rw [e,direction,dilate_inv (pos_rad hx).ne']

theorem smooth_radial :
    SmoothOn rad annulus ∧ SmoothOn (fun x => (rad x)⁻¹) annulus := by
  let U := {x : V | 0 < squareSum 2 5 x}
  have su : annulus ⊆ U := fun x hx => by
    change 0 < squareSum 2 5 x
    rw [← rad_sq]
    exact sq_pos_of_pos (pos_rad hx)
  have hu : IsOpen U := isOpen_lt continuous_const contDiff_squareSum25.continuous
  have d : ContDiffOn ℝ ∞ rad U := contDiff_squareSum25.contDiffOn.sqrt
    (fun x h => (show 0 < squareSum 2 5 x from h).ne')
  have i : ContDiffOn ℝ ∞ (fun x => (rad x)⁻¹) U :=
    d.inv (fun _ h => (Real.sqrt_pos.mpr h).ne')
  exact ⟨fun _ h => ⟨U,hu,su h,rad,d,fun _ _ => rfl⟩,
    fun _ h => ⟨U,hu,su h,_,i,fun _ _ => rfl⟩⟩

theorem smooth_angle : SmoothOn direction annulus :=
  smooth_dilate smooth_radial.2 (.id _)

theorem smooth_depth (a : ℝ) : SmoothOn (depth a) annulus :=
  (SmoothOn.of_contDiff (show ContDiff ℝ ∞ (fun s : ℝ => 2*a*(1-s)) by fun_prop)).comp
    smooth_radial.1 (mapsTo_univ _ _)

end Brunnian.SmoothCollar
