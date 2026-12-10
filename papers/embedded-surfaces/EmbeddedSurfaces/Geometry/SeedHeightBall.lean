import EmbeddedSurfaces.Geometry.SeedCutBallFloor
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A solid above a closed planar disk, bounded by the graphs of ±h, is a
three-ball if h is nonnegative and positive on the open disk. The zero set
on the perimeter is arbitrary; the cut faces can keep positive thickness. -/
noncomputable section
open Set Function Topology Filter
namespace EmbeddedSurfaces.Geometry.Seed.HeightBall
open CutBall
abbrev Square := ↥(Metric.closedBall (0:Plane) 1)
abbrev Cube := ↥(Metric.closedBall (0:Plane × ℝ) 1)
abbrev Interval := ↥(Icc (-1:ℝ) 1)

private def coverMap {Y : Type*} [TopologicalSpace Y] (h : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) :
    C(Y × Interval, thickening h) where
  toFun q := ⟨(q.1,h q.1*q.2.val),by
    change |h q.1*q.2.val| ≤ h q.1
    rw [abs_mul,abs_of_nonneg (hn _)]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr q.2.property) (hn q.1)⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

private theorem onto {Y : Type*} [TopologicalSpace Y] (h : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) :
    Surjective (coverMap h hn) := by
  intro q
  have bound : |q.val.2| ≤ h q.val.1 := q.property
  by_cases hz : h q.val.1 = 0
  · have e : q.val.2 = 0 := abs_nonpos_iff.mp (hz ▸ bound)
    exact ⟨(q.val.1,⟨0,by constructor <;> norm_num⟩),Subtype.ext (Prod.ext rfl (by
      change h q.val.1 * 0 = q.val.2; rw [e,mul_zero]))⟩
  · have hp := lt_of_le_of_ne (hn _) (Ne.symm hz)
    have hI : |q.val.2 / h q.val.1| ≤ 1 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]; exact bound
    exact ⟨(q.val.1,⟨_,abs_le.mp hI⟩),Subtype.ext (Prod.ext rfl (by
      change h q.val.1 * (q.val.2 / h q.val.1) = q.val.2; field_simp))⟩

private theorem fiber {Y : Type*} [TopologicalSpace Y] (h : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x)
    (v w : Y × Interval) :
    coverMap h hn v = coverMap h hn w ↔ v.1 = w.1 ∧ (h v.1 = 0 ∨ v.2 = w.2) := by
  rcases v with ⟨x,u⟩
  rcases w with ⟨y,v⟩
  constructor
  · intro e
    obtain rfl : x = y := congrArg (fun q : thickening h => q.val.1) e
    have he : h x * u.val = h x * v.val := congrArg (fun q : thickening h => q.val.2) e
    exact ⟨rfl,or_iff_not_imp_left.mpr (fun n => Subtype.ext (mul_left_cancel₀ n he))⟩
  · rintro ⟨rfl,hz|rfl⟩
    · exact Subtype.ext (Prod.ext rfl (by change h x * u.val = h x * v.val; simp [hz]))
    · rfl

/-- Changing the height while preserving its zero set preserves the solid.
The homeomorphism covers the identity on the base. -/
def changeHeight {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h k : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) (kn : ∀ x, 0 ≤ k x)
    (hz : ∀ x, h x = 0 ↔ k x = 0) : thickening h ≃ₜ thickening k := by
  let f := coverMap h hn
  let a := coverMap k kn
  have hf := onto h hn
  have ha := onto k kn
  have eqv (u v : Y × Interval) : f u = f v ↔ a u = a v := by
    rw [fiber,fiber,hz]
  let F (x : thickening h) := a (hf x).choose
  have factor (v : Y × Interval) : F (f v) = a v :=
    (eqv _ v).mp (hf (f v)).choose_spec
  have inj : Injective F := by
    intro x y e
    exact (hf x).choose_spec.symm.trans (((eqv _ _).mpr e).trans (hf y).choose_spec)
  have sur : Surjective F := fun x => let ⟨v,hv⟩ := ha x; ⟨f v,(factor v).trans hv⟩
  letI : CompactSpace (thickening h) := hf.compactSpace f.continuous
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,sur⟩)
  have q := f.continuous.isClosedMap.isQuotientMap f.continuous hf
  apply q.continuous_iff.mpr
  exact a.continuous.congr (fun v => (factor v).symm)

def changeBase {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (h : C(X,ℝ)) :
    thickening h ≃ₜ thickening (h.comp (⟨e.symm,e.symm.continuous⟩ : C(Y,X))) where
  toFun v := ⟨(e v.val.1,v.val.2),by change _ ≤ h (e.symm (e v.val.1)); rw [e.symm_apply_apply]; exact v.property⟩
  invFun v := ⟨(e.symm v.val.1,v.val.2),v.property⟩
  left_inv v := Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
  right_inv v := Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

private def direction (x : Plane) : Square := ⟨‖x‖⁻¹ • x,by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  by_cases hx : x = 0
  · simp [hx]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private def lateral (h : C(Square,ℝ)) (x : Plane) : ℝ :=
  ‖x‖ * min 1 (max 0 (h (direction x)))

private theorem lateral_bounds (h : C(Square,ℝ)) (x : Plane) :
    0 ≤ lateral h x ∧ lateral h x ≤ ‖x‖ :=
  ⟨mul_nonneg (norm_nonneg _) (le_min zero_le_one (le_max_left ..)),
   by unfold lateral; exact (mul_le_mul_of_nonneg_left (min_le_left ..) (norm_nonneg x)).trans_eq (mul_one _)⟩

private theorem lateral_cont (h : C(Square,ℝ)) : Continuous (lateral h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    change Tendsto (lateral h) (𝓝 0) (𝓝 (lateral h 0))
    rw [show lateral h 0 = 0 by simp [lateral]]
    exact squeeze_zero (fun y => (lateral_bounds h y).1) (fun y => (lateral_bounds h y).2)
      (by simpa only [norm_zero] using (continuous_norm.tendsto (0:Plane)))
  · have hc : ContinuousAt direction x :=
      tendsto_subtype_rng.mpr ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)
    exact continuous_norm.continuousAt.mul (continuousAt_const.min (continuousAt_const.max (h.continuous.continuousAt.comp hc)))

private theorem lateral_smul (h : C(Square,ℝ)) (t : ℝ) (ht : 0 ≤ t) (x : Plane) :
    lateral h (t • x) = t*lateral h x := by
  rcases ht.eq_or_lt with he|hp
  · rw [←he,zero_smul,zero_mul]; simp [lateral]
  have hv : direction (t • x) = direction x := by
    apply Subtype.ext
    change ‖t • x‖⁻¹ • (t • x) = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
    rfl
  simp [lateral,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_assoc]

private def roof (h : C(Square,ℝ)) : C(Square,ℝ) :=
  ⟨fun x => 1-‖x.val‖+lateral h x.val,
    (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).add ((lateral_cont h).comp continuous_subtype_val)⟩

private theorem radius_le (x : Square) : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

private theorem roof_nonneg (h : C(Square,ℝ)) (x : Square) : 0 ≤ roof h x :=
  add_nonneg (sub_nonneg.mpr (radius_le x)) (lateral_bounds h x.val).1

private theorem roof_zero (h : C(Square,ℝ)) (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x : Square, ‖x.val‖ < 1 → 0 < h x) (x : Square) : h x = 0 ↔ roof h x = 0 := by
  rcases (radius_le x).lt_or_eq with hi|he
  · exact iff_of_false (hp x hi).ne' (add_pos_of_pos_of_nonneg (sub_pos.mpr hi) (lateral_bounds h _).1).ne'
  · have hv : direction x.val = x := Subtype.ext (by simp [direction,he])
    change h x = 0 ↔ 1-‖x.val‖ + (‖x.val‖ * min 1 (max 0 (h (direction x.val)))) = 0
    rw [hv,he,max_eq_right (hn x)]
    constructor
    · intro z; simp [z]
    · intro z; by_contra n
      have := lt_min zero_lt_one (lt_of_le_of_ne (hn x) (Ne.symm n))
      linarith

private def gauge (h : C(Square,ℝ)) (v : Plane × ℝ) :=
  max ‖v.1‖ (|v.2|+‖v.1‖-lateral h v.1)

private theorem gauge_bounds (h : C(Square,ℝ)) (v : Plane × ℝ) :
    ‖v‖ ≤ gauge h v ∧ gauge h v ≤ 2*‖v‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  have hl := lateral_bounds h v.1
  refine ⟨max_le (le_max_left ..) (?_ : |v.2| ≤ gauge h v),max_le ?_ ?_⟩
  · exact (by linarith : |v.2| ≤ |v.2|+‖v.1‖-lateral h v.1).trans (le_max_right ..)
  · linarith [le_max_left ‖v.1‖ |v.2|,norm_nonneg v.1]
  · linarith [le_max_left ‖v.1‖ |v.2|,le_max_right ‖v.1‖ |v.2|]

private theorem gauge_cont (h : C(Square,ℝ)) : Continuous (gauge h) := by
  unfold gauge
  exact (continuous_norm.comp continuous_fst).max
    ((continuous_snd.abs.add (continuous_norm.comp continuous_fst)).sub ((lateral_cont h).comp continuous_fst))

private theorem gauge_smul (h : C(Square,ℝ)) (t : ℝ) (ht : 0 ≤ t) (v : Plane × ℝ) :
    gauge h (t • v) = t * gauge h v := by
  change max ‖t • v.1‖ (|t*v.2|+‖t • v.1‖-lateral h (t • v.1)) = _
  rw [lateral_smul h t ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,abs_mul,abs_of_nonneg ht]
  unfold gauge
  rw [mul_max_of_nonneg _ _ ht,mul_sub,mul_add]

private def unitBody (h : C(Square,ℝ)) : Set (Plane × ℝ) := {v | gauge h v ≤ 1}
private def shrink (h : C(Square,ℝ)) (v : Plane × ℝ) := (‖v‖/gauge h v) • v

private theorem gauge_shrink (h : C(Square,ℝ)) (v : Plane × ℝ) : gauge h (shrink h v) = ‖v‖ := by
  unfold shrink
  have b := gauge_bounds h v
  rw [gauge_smul h _ (div_nonneg (norm_nonneg _) ((norm_nonneg v).trans b.1))]
  by_cases hv : v = 0
  · simp [hv]
  · field_simp [(lt_of_lt_of_le (norm_pos_iff.mpr hv) b.1).ne']

private theorem shrink_cont (h : C(Square,ℝ)) : Continuous (shrink h) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    change Tendsto (shrink h) (𝓝 0) (𝓝 (shrink h 0))
    rw [show shrink h 0 = 0 by simp [shrink]]
    apply squeeze_zero_norm (a := fun v : Plane × ℝ => ‖v‖)
    · intro x
      have b := gauge_bounds h x
      have hn := norm_nonneg x
      rw [shrink,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (hn.trans b.1))]
      exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ b.1 (hn.trans b.1)) hn).trans_eq (one_mul _)
    · simpa only [norm_zero] using (continuous_norm.tendsto (0 : Plane × ℝ))
  · exact (continuous_norm.continuousAt.div (gauge_cont h).continuousAt
      (lt_of_lt_of_le (norm_pos_iff.mpr hv) (gauge_bounds h v).1).ne').smul continuousAt_id

private def radial (h : C(Square,ℝ)) : Cube ≃ₜ unitBody h := by
  let f (x : Cube) : unitBody h := ⟨shrink h x.val,by
    change gauge h (shrink h x.val) ≤ 1
    rw [gauge_shrink]; simpa only [Metric.mem_closedBall,dist_zero_right] using x.property⟩
  let inv (q : unitBody h) : Cube := ⟨(gauge h q.val/‖q.val‖) • q.val,by
    have b := gauge_bounds h q.val
    have hn := norm_nonneg q.val
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hn.trans b.1) hn)]
    by_cases hz : q.val = 0
    · simp [hz]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]; exact q.property⟩
  have left (x : Cube) : inv (f x) = x := by
    apply Subtype.ext
    change (gauge h (shrink h x.val)/‖shrink h x.val‖) • shrink h x.val = x.val
    rw [gauge_shrink,shrink,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) ((norm_nonneg _).trans (gauge_bounds h _).1)),smul_smul]
    by_cases hz : x.val = 0
    · simp [hz]
    · rw [show (‖x.val‖/((‖x.val‖/gauge h x.val)*‖x.val‖))*(‖x.val‖/gauge h x.val) = 1 by
            field_simp [(norm_ne_zero_iff.mpr hz),(lt_of_lt_of_le (norm_pos_iff.mpr hz) (gauge_bounds h x.val).1).ne']]
      exact one_smul _ _
  have right (q : unitBody h) : f (inv q) = q := by
    apply Subtype.ext
    let t := gauge h q.val/‖q.val‖
    change (‖t • q.val‖/gauge h (t • q.val)) • (t • q.val) = q.val
    have hpos := (norm_nonneg q.val).trans (gauge_bounds h q.val).1
    have ht : 0 ≤ t := div_nonneg hpos (norm_nonneg _)
    rw [gauge_smul h t ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,smul_smul]
    by_cases hz : q.val = 0
    · simp [hz]
    · have n := norm_ne_zero_iff.mpr hz
      have gn := (lt_of_lt_of_le (norm_pos_iff.mpr hz) (gauge_bounds h _).1).ne'
      rw [show (t*‖q.val‖/(t*gauge h q.val))*t = 1 by dsimp [t]; field_simp [n,gn]]
      exact one_smul _ _
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨f,inv,left,right⟩)
    (Continuous.subtype_mk ((shrink_cont h).comp continuous_subtype_val) _)

private def roofEquiv (h : C(Square,ℝ)) : unitBody h ≃ₜ thickening (roof h) where
  toFun q := ⟨(⟨q.val.1,by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]; exact (le_max_left ..).trans q.property⟩,q.val.2),by
    have b := (le_max_right ‖q.val.1‖ (|q.val.2|+‖q.val.1‖-lateral h q.val.1)).trans q.property
    change |q.val.2| ≤ 1-‖q.val.1‖+lateral h q.val.1
    linarith⟩
  invFun q := ⟨(q.val.1.val,q.val.2),by
    change max ‖q.val.1.val‖ (|q.val.2|+‖q.val.1.val‖-lateral h q.val.1.val) ≤ 1
    have b : |q.val.2| ≤ 1-‖q.val.1.val‖+lateral h q.val.1.val := q.property
    exact max_le (radius_le _) (by linarith)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by fun_prop

/-- The compact solid over the square is a standard closed three-ball in
the product norm, allowing vanishing on any part of the perimeter. -/
def ball (h : C(Square,ℝ)) (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x : Square, ‖x.val‖ < 1 → 0 < h x) : thickening h ≃ₜ Cube :=
  ((changeHeight h (roof h) hn (roof_nonneg h) (roof_zero h hn hp)).trans
    (roofEquiv h).symm).trans (radial h).symm

private theorem changeHeight_fst {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h k : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) (kn : ∀ x, 0 ≤ k x)
    (hz : ∀ x, h x = 0 ↔ k x = 0) (v : thickening h) :
    ((changeHeight h k hn kn hz) v).val.1 = v.val.1 := by
  let c := (onto h hn v).choose
  change c.1 = v.val.1
  exact congrArg (fun q : thickening h => q.val.1) (onto h hn v).choose_spec

private theorem radial_value (h : C(Square,ℝ)) (v : Cube) :
    (radial h v).val = shrink h v.val := rfl

private theorem radial_norm (h : C(Square,ℝ)) (x : unitBody h) :
    ‖((radial h).symm x).val‖ = gauge h x.val := by
  let y := (radial h).symm x
  have hy := congrArg (fun q : unitBody h => gauge h q.val) ((radial h).apply_symm_apply x)
  change gauge h ((radial h y).val) = gauge h x.val at hy
  rw [radial_value,gauge_shrink] at hy
  exact hy

/-- A noncollapsed vertical face over the perimeter lies on the boundary of
the three-ball, including all points in the interior of that face. -/
theorem ball_perimeter (h : C(Square,ℝ)) (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x : Square, ‖x.val‖ < 1 → 0 < h x) (v : thickening h)
    (hv : ‖v.val.1.val‖ = 1) : ‖((ball h hn hp) v).val‖ = 1 := by
  let w := changeHeight h (roof h) hn (roof_nonneg h) (roof_zero h hn hp) v
  let x : unitBody h := (roofEquiv h).symm w
  have eqn : w.val.1 = v.val.1 := changeHeight_fst h (roof h) hn (roof_nonneg h) (roof_zero h hn hp) v
  have hx : ‖w.val.1.val‖ = 1 := (congrArg (fun q : Square => ‖q.val‖) eqn).trans hv
  have hn' : ‖x.val.1‖ ≤ gauge h x.val := le_max_left _ _
  have he : 1 ≤ gauge h x.val := (show 1 ≤ ‖w.val.1.val‖ from hx.ge).trans hn'
  exact (radial_norm h x).trans (le_antisymm x.property he)

/-- The vertical comparison fixes the base and preserves the normalized
signed fiber parameter, including a collapsed fiber. -/
theorem changeHeight_value {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h k : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) (kn : ∀ x, 0 ≤ k x)
    (hz : ∀ x, h x = 0 ↔ k x = 0) (v : thickening h) (x : Y) (s : Interval)
    (hv : v.val=(x,h x*s.val)) : ((changeHeight h k hn kn hz) v).val=(x,k x*s.val) := by
  let p : Y × Interval := (onto h hn v).choose
  have he : coverMap h hn p=coverMap h hn (x,s) := (onto h hn v).choose_spec.trans (Subtype.ext hv)
  have eqn : coverMap k kn p=coverMap k kn (x,s) := by
    rw [fiber] at he ⊢; exact ⟨he.1,he.2.imp_left (hz _).mp⟩
  exact congrArg Subtype.val eqn

theorem changeHeight_same {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h k : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) (kn : ∀ x, 0 ≤ k x)
    (hz : ∀ x, h x = 0 ↔ k x = 0) (v : thickening h) (eqn : h v.val.1=k v.val.1) :
    ((changeHeight h k hn kn hz) v).val=v.val := by
  obtain ⟨⟨x,s⟩,hv⟩ := onto h hn v
  have ex : v.val=(x,h x*s.val) := (congrArg Subtype.val hv).symm
  rw [changeHeight_value h k hn kn hz v x s ex,ex]
  change h v.val.1=k v.val.1 at eqn; rw [ex] at eqn; rw [eqn]

/-- Interior points of noncollapsed vertical fibers remain interior in the
corresponding fibers of the height comparison. -/
theorem changeHeight_strict {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h k : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) (kn : ∀ x, 0 ≤ k x)
    (hz : ∀ x, h x = 0 ↔ k x = 0) (v : thickening h) (hv : |v.val.2|<h v.val.1) :
    let w := changeHeight h k hn kn hz v
    w.val.1=v.val.1 ∧ |w.val.2|<k v.val.1 := by
  let x := v.val.1
  have hp : 0<h x := (abs_nonneg _).trans_lt hv
  have kp : 0<k x := (kn x).lt_of_ne (fun e => hp.ne' ((hz x).mpr e.symm))
  have hs : |v.val.2/h x|<1 := by rw [abs_div,abs_of_pos hp,div_lt_one hp]; exact hv
  let s : Interval := ⟨v.val.2/h x,abs_le.mp hs.le⟩
  have e := changeHeight_value h k hn kn hz v x s (Prod.ext rfl (by change v.val.2=h x*(v.val.2/h x); field_simp))
  dsimp only; rw [e]; refine ⟨rfl,?_⟩
  change |k x*s.val|<k x; rw [abs_mul,abs_of_pos kp]; exact mul_lt_of_lt_one_right kp hs

theorem changeHeight_reflect_strict {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h k : C(Y,ℝ)) (hn : ∀ x, 0 ≤ h x) (kn : ∀ x, 0 ≤ k x)
    (hz : ∀ x, h x = 0 ↔ k x = 0) (v : thickening h)
    (hw : let w := changeHeight h k hn kn hz v; |w.val.2|<k w.val.1) :
    |v.val.2|<h v.val.1 := by
  obtain ⟨⟨x,s⟩,e⟩ := onto h hn v
  have ev : v.val=(x,h x*s.val) := (congrArg Subtype.val e).symm
  have mapped := changeHeight_value h k hn kn hz v x s ev
  dsimp only at hw
  rw [mapped] at hw
  change |k x*s.val| < k x at hw
  have kp := (abs_nonneg _).trans_lt hw
  rw [abs_mul,abs_of_pos kp] at hw
  have hs : |s.val|<1 := lt_of_mul_lt_mul_left (hw.trans_eq (mul_one _).symm) kp.le
  have hp : 0 < h x := (hn x).lt_of_ne (fun e => kp.ne' ((hz x).mp e.symm))
  rw [ev]
  exact (abs_mul _ _).trans_lt (by rw [abs_of_pos hp]; exact mul_lt_of_lt_one_right hp hs)

end EmbeddedSurfaces.Geometry.Seed.HeightBall
