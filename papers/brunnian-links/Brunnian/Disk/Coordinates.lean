module

public import Brunnian.Relative.Complement
public import Brunnian.Partner.Continuation

/-!
# Coordinates of a disk tube

The first pair of coordinates is normal and the second belongs to the
core disk. Both radial variables here are squared radii.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function KnotUnits Stereo SphericalCharts Packing Partner Fibers
open scoped ContDiff

variable {x y : V} {a b s t : ℝ}

theorem first_eq : squareSum 0 2 x = fstSq x := by rw [squareSum02]; rfl
theorem second_eq : squareSum 2 4 x = sndSq x := by
  rw [← Puncture.sq_right,squareSum02]
  rfl

theorem first_sm : ContDiff ℝ ∞ fstSq := by unfold fstSq norm2 first; fun_prop
theorem second_sm : ContDiff ℝ ∞ sndSq := by unfold sndSq norm2 second; fun_prop

theorem first_nn (x : V) : 0 ≤ fstSq x := norm_nonneg _
theorem second_nn (x : V) : 0 ≤ sndSq x := norm_nonneg _

theorem first_scale (t : ℝ) (x : V) : fstSq (t • x) = t^2 * fstSq x := by
  rw [← first_eq,← first_eq,squareSum_smul]

theorem second_scale (t : ℝ) (x : V) : sndSq (t • x) = t^2 * sndSq x := by
  rw [← second_eq,← second_eq,squareSum_smul]

theorem core_iff (h : x ∈ block) : x ∉ core ↔ 0 < fstSq x :=
  first_eq ▸ Puncture.del_core h

theorem normal_iff : x ∈ normalOpen ↔ x ∈ block ∧ fstSq x < 1 := by
  change x ∈ block ∧ squareSum 0 2 x < 1 ↔ _
  rw [first_eq]

theorem corner_iff : x ∈ corner ↔ x ∈ block ∧ fstSq x = 1 ∧ sndSq x = 1 := by
  change x ∈ block ∧ squareSum 0 2 x = 1 ∧ squareSum 2 4 x = 1 ↔ _
  rw [first_eq,second_eq]

def stretch (a b : ℝ) (x : V) :=
  pt (a*x 0) (a*x 1) (b*x 2) (b*x 3) 0

theorem stretch_plane (a b : ℝ) (x : V) : stretch a b x ∈ plane 4 := pt_plane4 _ _ _ _

theorem stretch_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => stretch p.1 p.2.1 p.2.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold stretch pt
  split_ifs <;> fun_prop

theorem stretch_sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {a b : E → ℝ} {v : E → V}
    (ha : SmoothOn a X) (hb : SmoothOn b X) (hv : SmoothOn v X) :
    SmoothOn (fun x => stretch (a x) (b x) (v x)) X :=
  (SmoothOn.of_contDiff stretch_smooth).comp (ha.combine (hb.combine hv)) (mapsTo_univ _ _)

theorem stretch_one (hx : x ∈ plane 4) : stretch 1 1 x = x := by
  simp only [stretch,one_mul,unpack4 hx]

theorem stretch_trans (a b s t : ℝ) (x : V) :
    stretch a b (stretch s t x) = stretch (a*s) (b*t) x := by
  change pt (a*(s*_)) (a*(s*_)) (b*(t*_)) (b*(t*_)) 0 = _
  simp only [stretch,mul_assoc]

theorem stretch_cancel (hx : x ∈ plane 4) (ha : a * s = 1) (hb : b * t = 1) :
    stretch a b (stretch s t x) = x := by
  rw [stretch_trans,ha,hb,stretch_one hx]

theorem first_stretch (a b : ℝ) (x : V) : fstSq (stretch a b x) = a^2 * fstSq x := by
  change (a * x 0)^2 + (a * x 1)^2 = a^2 * (x 0^2 + x 1^2)
  rw [mul_pow,mul_pow,mul_add]

theorem second_stretch (a b : ℝ) (x : V) : sndSq (stretch a b x) = b^2 * sndSq x := by
  change (b * x 2)^2 + (b * x 3)^2 = b^2 * (x 2^2 + x 3^2)
  rw [mul_pow,mul_pow,mul_add]

theorem first_combo (a b : ℝ) (x y : V) (he : a+b = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fstSq (a • x + b • y) ≤ a * fstSq x + b * fstSq y := by
  have aux (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v)),
      congrArg (fun t => t*(a*u^2+b*v^2)) he]
  change (a*x 0+b*y 0)^2+(a*x 1+b*y 1)^2 ≤ a*(x 0^2+x 1^2)+b*(y 0^2+y 1^2)
  linarith only [aux (x 0) (y 0),aux (x 1) (y 1)]

theorem second_combo (a b : ℝ) (x y : V) (he : a+b = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sndSq (a • x + b • y) ≤ a * sndSq x + b * sndSq y :=
  first_combo a b (right 2 x) (right 2 y) he ha hb

theorem plane_convex (n : ℕ) : Convex ℝ (plane n) := by
  intro x hx y hy a b _ _ _ i hi
  simp [hx i hi,hy i hi]

theorem core_interior_convex : Convex ℝ {x ∈ plane 4 | sndSq x < 1} := by
  intro x hx y hy a b ha hb e
  refine ⟨plane_convex _ hx.1 hy.1 ha hb e,(second_combo a b x y e ha hb).trans_lt ?_⟩
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at e
    simpa [← h,e] using hy.2
  nlinarith only [e,mul_lt_mul_of_pos_left hx.2 h,mul_le_mul_of_nonneg_left hy.2.le hb]

theorem unique_block : UniqueDiffOn ℝ (selectPlane 4 ⁻¹' block) := by
  have e : selectPlane 4 ⁻¹' block = {x : V | fstSq x ≤ 1 ∧ sndSq x ≤ 1} := by
    ext x
    rw [mem_preimage,block_iff,and_iff_right (selectPlane_mem _ _)]
    rfl
  rw [e]
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    constructor
    · exact (first_combo a b x y hab ha hb).trans
        ((add_le_add (mul_le_of_le_one_right ha hx.1)
          (mul_le_of_le_one_right hb hy.1)).trans_eq hab)
    · exact (second_combo a b x y hab ha hb).trans
        ((add_le_add (mul_le_of_le_one_right ha hx.2)
          (mul_le_of_le_one_right hb hy.2)).trans_eq hab)
  · have ho := (isOpen_lt first_sm.continuous (continuous_const (y := (1:ℝ)))).inter
      (isOpen_lt second_sm.continuous (continuous_const (y := (1:ℝ))))
    have sub : {x : V | fstSq x < 1} ∩ {x : V | sndSq x < 1} ⊆
        {x : V | fstSq x ≤ 1 ∧ sndSq x ≤ 1} := fun _ h => ⟨h.1.le,h.2.le⟩
    refine ⟨0,interior_maximal sub ho ?_⟩
    simp [fstSq,sndSq,norm2,first,second]

end Brunnian.Relative.Tube
