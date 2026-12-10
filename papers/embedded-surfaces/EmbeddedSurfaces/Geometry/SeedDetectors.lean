import EmbeddedSurfaces.Geometry.SeedCycles
import EmbeddedSurfaces.Geometry.SeedDouble

/-! Circle-valued tests dual to the disk boundaries. They agree on both
sheets at every seam and take the parameter circle identically on their own
disk boundary. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.Cycles
variable {g : ℕ}

private def radialLength (i : Fin g) (p : Plane) := Real.sqrt ((p.1-center i)^2+p.2^2)
private def outerLength (i : Fin g) (p : Plane) := Real.sqrt ((radius g)^2-2*center i*p.1+(center i)^2)
private def window (u : ℝ) := max 0 (min 1 (2-|u|))
private def weight (i : Fin g) (p : Plane) :=
  window (p.1-center i)*((outerLength i p-radialLength i p)/(outerLength i p-1))
private def diskX (i : Fin g) (p : Plane) := 1-2*weight i p

private theorem window_unit {u : ℝ} (hu : |u| ≤ 1) : window u=1 := by
  simp [window,min_eq_left (show 1 ≤ 2-|u| by linarith)]
private theorem window_vanish {u : ℝ} (hu : 2 ≤ |u|) : window u=0 := by
  unfold window; apply max_eq_left; exact (min_le_right ..).trans (by linarith)
private theorem lengths (i : Fin g) (p : domain g) :
    1 ≤ radialLength i p.val ∧ radialLength i p.val ≤ outerLength i p.val ∧ 1 < outerLength i p.val := by
  have ho := p.property.1
  have hi := p.property.2 i
  unfold outer at ho
  unfold hole at hi
  let x := p.val.1
  let y := p.val.2
  have H : (x-center i)^2+y^2 ≤ (radius g)^2-2*center i*x+(center i)^2 := by
    dsimp [x,y]; nlinarith
  have hbound : x ≤ radius g := by
    have hx : |x| ≤ radius g := by rw [← abs_of_pos (radius_pos g),←sq_le_sq]; dsimp [x]; nlinarith [sq_nonneg p.val.2]
    exact (abs_le.mp hx).2
  have hlarge : 1 < (radius g)^2-2*center i*x+(center i)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hbound (center_pos i).le
    have hm := center_margin i
    nlinarith [sq_nonneg (radius g-center i-1)]
  change 1 ≤ √((x-center i)^2+y^2) ∧ _ ≤ _ ∧ _
  refine ⟨(Real.le_sqrt (by norm_num) (by positivity)).2 (by dsimp [x,y]; linarith),Real.sqrt_le_sqrt H,?_⟩
  change 1 < Real.sqrt _
  exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using hlarge)

private theorem diskX_bounds (i : Fin g) (q : domain g) : |diskX i q.val| ≤ 1 := by
  obtain ⟨hr,ho,hd⟩ := lengths i q
  have hw : window (q.val.1-center i) ≤ 1 := max_le zero_le_one (min_le_left ..)
  have hw' : 0 ≤ window (q.val.1-center i) := le_max_left .. 
  have ha : 0 ≤ (outerLength i q.val - radialLength i q.val)/(outerLength i q.val-1) :=
    div_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hd.le)
  have hb : (outerLength i q.val - radialLength i q.val)/(outerLength i q.val-1) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hd)).mpr (by linarith)
  unfold diskX weight
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hw' ha,mul_le_mul hw hb ha zero_le_one]

private theorem weight_at_hole (i : Fin g) (p : domain g) (hi : hole i p.val=0) : weight i p.val=1 := by
  have h : (p.val.1-center i)^2+p.val.2^2=1 := by unfold hole at hi; linarith
  have hx : |p.val.1-center i| ≤ 1 := by rw [←abs_one,← sq_le_sq]; nlinarith [sq_nonneg p.val.2]
  have hr : radialLength i p.val = 1 := by simp [radialLength,h]
  have hd := (lengths i p).2.2
  simp [weight,window_unit hx,hr,sub_ne_zero.mpr hd.ne']

private theorem weight_outer (i : Fin g) (p : Plane) (hm : outer g p=0) : weight i p=0 := by
  have H : outerLength i p = radialLength i p := by
    unfold outerLength radialLength
    congr 1
    unfold outer at hm; nlinarith
  simp [weight,H]

private theorem far_of_hole {i j : Fin g} (hne : i ≠ j) {p : Plane} (hj : hole j p=0) :
    2 ≤ |p.1-center i| := by
  have hx : |p.1-center j| ≤ 1 := by
    rw [←abs_one,←sq_le_sq]
    unfold hole at hj; nlinarith [sq_nonneg p.2]
  rcases lt_or_gt_of_ne hne with h | h
  · exact (show 2 ≤ p.1-center i by linarith [gap h,(abs_le.mp hx).1]).trans (le_abs_self _)
  · exact (show 2 ≤ -(p.1-center i) by linarith [gap h,(abs_le.mp hx).2]).trans (neg_le_abs _)

private theorem diskX_seam (i : Fin g) (p : surface g) (hz : p.val.2.2 = 0) :
    capHeight (diskX i (xy p.val)) = 0 := by
  have hm : xy p.val ∈ domain g := surface_domain p
  have he : profile g (xy p.val)=0 := by
    have h := p.property; change p.val.2.2^2-profile g (xy p.val) = 0 at h
    rw [hz] at h; linarith
  rcases (seam_iff _ _).mpr he with h | ⟨j,h⟩
  · simp [diskX,weight_outer i _ h,capHeight]
  · by_cases hh : i=j
    · subst j
      norm_num [diskX,weight_at_hole i ⟨_,hm⟩ h,capHeight]
    · simp [diskX,weight,window_vanish (far_of_hole hh h),capHeight]

private theorem diskX_continuous (i : Fin g) : Continuous (fun q : surface g => diskX i (xy q.val)) := by
  have hh (q : surface g) : outerLength i (xy q.val)-1 ≠ 0 :=
    sub_ne_zero.mpr (lengths i ⟨_,surface_domain q⟩).2.2.ne'
  have w : Continuous (fun q : surface g => window ((xy q.val).1-center i)) := by unfold window xy; fun_prop
  have o : Continuous (fun q : surface g => outerLength i (xy q.val)) := by unfold outerLength xy; fun_prop
  have r : Continuous (fun q : surface g => radialLength i (xy q.val)) := by unfold radialLength xy; fun_prop
  exact continuous_const.sub (continuous_const.mul (w.mul ((o.sub r).div (o.sub continuous_const) hh)))

/-- The sign of the imaginary coordinate follows the sheet, with automatic
agreement on the seams. -/
def transverseCircle (i : Fin g) : C(surface g,Circle) where
  toFun q := circle (diskX i (xy q.val))
    (if q.val.2.2 ≤ 0 then -capHeight (diskX i (xy q.val)) else capHeight (diskX i (xy q.val))) (by
      let x := diskX i (xy q.val)
      have hh : |x|≤1 := diskX_bounds i ⟨_,surface_domain q⟩
      have hsq : x^2 ≤ 1 := by nlinarith [sq_abs x,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+|x| by positivity)]
      have hc : (capHeight x)^2 = 1-x^2 := Real.sq_sqrt (by linarith)
      split <;> dsimp [x] at hc <;> nlinarith)
  continuous_toFun := by
    have hx := diskX_continuous i
    have hy : Continuous (fun q : surface g => capHeight (diskX i (xy q.val))) := by unfold capHeight; fun_prop
    have hs := Continuous.if_le hy.neg hy (show Continuous (fun q : surface g => q.val.2.2) by fun_prop)
      (continuous_const (y := (0:ℝ))) (fun q he => by
        change -capHeight (diskX i (xy q.val)) = _
        rw [diskX_seam i q he,neg_zero])
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp (hx.prodMk hs)

private theorem transverse_apply (i : Fin g) (q : surface g) :
    ((transverseCircle i q : Circle) : ℂ) = Complex.mk (diskX i (xy q.val))
      (if q.val.2.2 ≤ 0 then -capHeight (diskX i (xy q.val)) else capHeight (diskX i (xy q.val))) := rfl

private theorem coords_hole (i : Fin g) (z : Circle) : hole i (xy (holeCycle i z).val) = 0 := by
  change (center i+(vector z).1-center i)^2+(vector z).2^2-1=0
  simp [vector_sq]

theorem transverse_hole (i j : Fin g) : ∃ c : Circle, ∀ z, transverseCircle i (holeCycle j z)=c := by
  refine ⟨transverseCircle i (holeCycle j 1),fun z => ?_⟩
  have hi (q : Circle) : diskX i (xy (holeCycle j q).val) = if i=j then -1 else 1 := by
    by_cases h:i=j
    · subst j
      rw [diskX,weight_at_hole i ⟨_,surface_domain _⟩ (coords_hole i q)]; norm_num
    · simp [diskX,weight,window_vanish (far_of_hole h (coords_hole j q)),h]
  apply Circle.ext
  simp only [transverse_apply,hi]
  rfl

private theorem ordinate_lower (i : Fin g) (z : Circle) : 1 ≤ VerticalDisk.ordinate i (vector z).1 := by
  have h := VerticalDisk.parameter_bound (w := vector z) ((vector_sq z).le : vector z ∈ closedDisk)
  unfold VerticalDisk.ordinate
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (VerticalDisk.width_pos i).le)

private theorem disk_coord (i : Fin g) (z : Circle) : diskX i (xy (diskCycle i z).val) = (vector z).1 := by
  let y := VerticalDisk.ordinate i (vector z).1
  change 1-2*weight i (center i,y) = _
  have hD : outerLength i (center i,y) = VerticalDisk.top i := by
    unfold outerLength VerticalDisk.top
    congr 1
    ring
  have hr : radialLength i (center i,y) = y := by
    simp [radialLength,Real.sqrt_sq (show 0 ≤ y from zero_le_one.trans (ordinate_lower i z))]
  rw [weight,hD,hr]
  simp only [sub_self,abs_zero,window_unit (show |(0:ℝ)| ≤ 1 by norm_num),one_mul]
  have hn := sub_ne_zero.mpr (VerticalDisk.top_gt_one i).ne'
  unfold y VerticalDisk.ordinate VerticalDisk.width
  field_simp
  ring

theorem transverse_disk_self (i : Fin g) (z : Circle) : transverseCircle i (diskCycle i z)=z := by
  have hx := disk_coord i z
  let x := (vector z).1
  let y := (vector z).2
  have hcap : capHeight x = |y| := by
    unfold capHeight
    rw [show 1-x^2=y^2 by linarith [vector_sq z],Real.sqrt_sq_eq_abs]
  have hp : 0 < VerticalDisk.width i * Real.sqrt (VerticalDisk.factor i x) := mul_pos
    (VerticalDisk.width_pos i) (Real.sqrt_pos_of_pos (VerticalDisk.factor_pos i _ (VerticalDisk.parameter_bound
      ((vector_sq z).le : vector z ∈ closedDisk))))
  apply Circle.ext
  simp only [transverse_apply,hx]
  change Complex.mk x (if VerticalDisk.width i*Real.sqrt (VerticalDisk.factor i x)*y ≤ 0 then -capHeight x else capHeight x) = _
  rw [hcap]
  by_cases hy : y ≤ 0
  · rw [if_pos (mul_nonpos_of_nonneg_of_nonpos hp.le hy),abs_of_nonpos hy,neg_neg]; rfl
  · rw [if_neg (not_le_of_gt (mul_pos hp (lt_of_not_ge hy))),abs_of_pos (lt_of_not_ge hy)]; rfl

theorem transverse_disk_other {i j : Fin g} (hne : i ≠ j) : ∃ c : Circle, ∀ z, transverseCircle i (diskCycle j z)=c := by
  refine ⟨1,fun z => ?_⟩
  have hg : 2 ≤ |center j-center i| := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (show 2 ≤ center j-center i by linarith [gap h]).trans (le_abs_self _)
    · exact (show 2 ≤ -(center j-center i) by linarith [gap h]).trans (neg_le_abs _)
  have hx : diskX i (xy (diskCycle j z).val) = 1 := by
    unfold diskX weight
    change 1-2*(window (center j-center i)*_) = 1
    rw [window_vanish hg]; ring
  apply Circle.ext
  rw [transverse_apply,hx]
  simp [capHeight]
  rfl

end EmbeddedSurfaces.Geometry.Seed.Cycles
