import EmbeddedSurfaces.Geometry.SeedDisks

/-! Moving the explicit section of the solid from x=cᵢ to x=cᵢ+t.
The transverse square-root factor stays positive on an open set about the
whole closed parameter disk. In these smooth coordinates the boundary is
the ordinary unit circle in every transverse plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.DiskChart
variable {g : ℕ} (i : Fin g)
def hi (t : ℝ) := Real.sqrt ((radius g)^2-(center i+t)^2)
def lo (t : ℝ) := Real.sqrt (1-t^2)
def half (t : ℝ) := (hi i t-lo t)/2
def ord (t u : ℝ) := lo t+(1+u)*half i t
def mulFactor (t y : ℝ) := (hi i t+y)*(y+lo t)*∏ j ∈ Finset.univ.erase i, hole j (center i+t,y)
def scale (t y : ℝ) := half i t * Real.sqrt (mulFactor i t y)
def ok (t : ℝ) : Prop := 0 < (radius g)^2-(center i+t)^2 ∧ 0 < 1-t^2 ∧ 0 < half i t

def forward (q : Space) : Space :=
  (center i+q.1,ord i q.1 q.2.1,scale i q.1 (ord i q.1 q.2.1)*q.2.2)
def inverse (q : Space) : Space :=
  let t := q.1-center i
  (t,(q.2.1-lo t)/half i t-1,q.2.2/scale i t q.2.1)
def src : Set Space := {q | ok i q.1 ∧ 0 < mulFactor i q.1 (ord i q.1 q.2.1)}
def tgt : Set Space := {q | ok i (q.1-center i) ∧ 0 < mulFactor i (q.1-center i) q.2.1}

private theorem hi_cont : Continuous (hi i) := by unfold hi; fun_prop
private theorem lo_cont : Continuous lo := by unfold lo; fun_prop
private theorem half_cont : Continuous (half i) := ((hi_cont i).sub lo_cont).div_const 2
private theorem ord_cont : Continuous (fun q : Plane => ord i q.1 q.2) := by
  unfold ord; exact (lo_cont.comp continuous_fst).add ((continuous_const.add continuous_snd).mul ((half_cont i).comp continuous_fst))
private theorem factor_cont : Continuous (fun q : Plane => mulFactor i q.1 q.2) := by
  unfold mulFactor hole
  have h₁ := (hi_cont i).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have h₂ := lo_cont.comp (continuous_fst (X := ℝ) (Y := ℝ))
  fun_prop
private theorem ok_open : IsOpen {t | ok i t} := by
  change IsOpen ({t : ℝ | 0 < (radius g)^2-(center i+t)^2} ∩ ({t : ℝ | 0 < 1-t^2} ∩ {t | 0 < half i t}))
  exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (half_cont i)))
private theorem src_open : IsOpen (src i) := by
  change IsOpen ((Prod.fst : Space → ℝ) ⁻¹' {t | ok i t} ∩ {q | 0 < mulFactor i q.1 (ord i q.1 q.2.1)})
  have h₃ : Continuous (fun q : Space => mulFactor i q.1 (ord i q.1 q.2.1)) := by
    unfold mulFactor hole ord half hi lo; fun_prop
  exact ((ok_open i).preimage continuous_fst).inter (isOpen_lt continuous_const h₃)
private theorem tgt_open : IsOpen (tgt i) := by
  change IsOpen ((fun q : Space => q.1-center i) ⁻¹' {t | ok i t} ∩ {q | 0 < mulFactor i (q.1-center i) q.2.1})
  have h₁ : Continuous (fun q : Space => q.1-center i) := continuous_fst.sub continuous_const
  have h₃ : Continuous (fun q : Space => mulFactor i (q.1-center i) q.2.1) := by
    unfold mulFactor hole hi lo; fun_prop
  exact ((ok_open i).preimage h₁).inter (isOpen_lt continuous_const h₃)

private theorem smooth_factors {t y : ℝ} (h : ok i t) (pos : 0 < mulFactor i t y) :
    ContDiffAt ℝ ∞ (fun u : Plane => scale i u.1 u.2) (t,y) := by
  have ha : ContDiffAt ℝ ∞ (hi i) t := (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => (radius g)^2-(center i+u)^2)).contDiffAt.sqrt h.1.ne'
  have hb : ContDiffAt ℝ ∞ lo t := (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => 1-u^2)).contDiffAt.sqrt h.2.1.ne'
  have hc := ha.comp (t,y) contDiffAt_fst
  have hd := hb.comp (t,y) contDiffAt_fst
  have hf : ContDiffAt ℝ ∞ (fun q : Plane => mulFactor i q.1 q.2) (t,y) := by unfold mulFactor hole; fun_prop
  exact ((hc.sub hd).div_const 2).mul (hf.sqrt pos.ne')

private theorem upper_smooth {t : ℝ} (h : ok i t) : ContDiffAt ℝ ∞ (hi i) t :=
  (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => (radius g)^2-(center i+u)^2)).contDiffAt.sqrt h.1.ne'
private theorem lower_smooth {t : ℝ} (h : ok i t) : ContDiffAt ℝ ∞ lo t :=
  (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => 1-u^2)).contDiffAt.sqrt h.2.1.ne'
private theorem half_smooth {t : ℝ} (h : ok i t) : ContDiffAt ℝ ∞ (half i) t :=
  ((upper_smooth i h).sub (lower_smooth i h)).div_const 2

private theorem smooth_forward {q : Space} (h : q ∈ src i) : ContDiffAt ℝ ∞ (forward i) q := by
  have ha := (lower_smooth i h.1).comp q contDiffAt_fst
  have hb := (half_smooth i h.1).comp q contDiffAt_fst
  have ho : ContDiffAt ℝ ∞ (fun w : Space => ord i w.1 w.2.1) q :=
    ha.add ((contDiffAt_const.add (contDiffAt_fst.comp q contDiffAt_snd)).mul hb)
  have hs := (smooth_factors i h.1 h.2).comp q (contDiffAt_fst.prodMk ho)
  exact (contDiffAt_const.add contDiffAt_fst).prodMk (ho.prodMk (hs.mul (contDiffAt_snd.comp q contDiffAt_snd)))
private theorem smooth_inverse {q : Space} (h : q ∈ tgt i) : ContDiffAt ℝ ∞ (inverse i) q := by
  have ht : ContDiffAt ℝ ∞ (fun w : Space => w.1-center i) q := contDiffAt_fst.sub contDiffAt_const
  have hd := (half_smooth i h.1).comp q ht
  have hb := (lower_smooth i h.1).comp q ht
  have hs := (smooth_factors i h.1 h.2).comp q (ht.prodMk (contDiffAt_fst.comp q contDiffAt_snd))
  have sn : scale i (q.1-center i) q.2.1 ≠ 0 := mul_ne_zero h.1.2.2.ne' (Real.sqrt_pos.2 h.2).ne'
  exact ht.prodMk (((((contDiffAt_fst.comp q contDiffAt_snd).sub hb).div hd h.1.2.2.ne').sub contDiffAt_const).prodMk
    ((contDiffAt_snd.comp q contDiffAt_snd).div hs sn))

private theorem coord_inv {t : ℝ} (h : ok i t) (y : ℝ) : ord i t ((y-lo t)/half i t-1) = y := by
  unfold ord; field_simp [h.2.2.ne']; ring

def chart : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun := forward i
  invFun := inverse i
  source := src i
  target := tgt i
  map_source' q h := by simpa only [tgt,mem_setOf_eq,forward,add_sub_cancel_left] using (show ok i q.1 ∧ 0 < mulFactor i q.1 (ord i q.1 q.2.1) from h)
  map_target' q h := by
    change ok i (q.1-center i) ∧ 0 < mulFactor i _ (ord i _ _)
    simp only [inverse,coord_inv i h.1]; exact h
  left_inv' q h := by
    have hp : scale i q.1 (ord i q.1 q.2.1) ≠ 0 := mul_ne_zero h.1.2.2.ne' (Real.sqrt_pos.2 h.2).ne'
    apply Prod.ext
    · simp [inverse,forward]
    apply Prod.ext
    · simp [inverse,forward,ord,h.1.2.2.ne']
    · simp only [inverse,forward,add_sub_cancel_left]; field_simp [hp]
  right_inv' q h := by
    have hp : scale i (q.1-center i) q.2.1 ≠ 0 := mul_ne_zero h.1.2.2.ne' (Real.sqrt_pos.2 h.2).ne'
    ext <;> simp [inverse,forward,coord_inv i h.1] <;> field_simp [hp]
  open_source := src_open i
  open_target := tgt_open i
  contMDiffOn_toFun := ContDiffOn.contMDiffOn (fun q h => (smooth_forward i h).contDiffWithinAt)
  contMDiffOn_invFun := ContDiffOn.contMDiffOn (fun q h => (smooth_inverse i h).contDiffWithinAt)

theorem level_chart {q : Space} (h : q ∈ src i) :
    level g (chart i q) = (half i q.1)^2 * mulFactor i q.1 (ord i q.1 q.2.1) * (q.2.1^2+q.2.2^2-1) := by
  change (scale i _ _ * q.2.2)^2 - profile g (center i+q.1,ord i q.1 q.2.1) = _
  rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hh := Real.sq_sqrt h.1.1.le
  have hl := Real.sq_sqrt h.1.2.1.le
  change hi i q.1 ^ 2 = _ at hh
  change lo q.1 ^ 2 = _ at hl
  simp only [scale,mul_pow,Real.sq_sqrt h.2.le]
  unfold mulFactor outer hole
  dsimp only
  rw [← hh,show center i + q.1-center i=q.1 by ring]
  have sub : q.1^2+(ord i q.1 q.2.1)^2-1 = (ord i q.1 q.2.1)^2-(lo q.1)^2 := by linarith
  rw [sub]
  unfold ord half
  ring

theorem at_zero (w : Plane) : forward i (0,w) = VerticalDisk.parametrization i w := by
  simp [forward,VerticalDisk.parametrization,scale,mulFactor,ord,half,lo,hi,
    VerticalDisk.width,VerticalDisk.top,VerticalDisk.factor,VerticalDisk.ordinate]

theorem includes_disk (w : closedDisk) : ((0:ℝ),w.val) ∈ src i := by
  have hh := VerticalDisk.top_sq i
  have hi₀ := VerticalDisk.top_gt_one i
  have ht : 0 < (radius g)^2-(center i)^2 := by nlinarith
  have h : ok i 0 := by simpa [ok,hi,lo,half,VerticalDisk.top] using
    (show 0 < (radius g)^2-(center i)^2 ∧ 0 < (Real.sqrt ((radius g)^2-(center i)^2)-1)/2 from ⟨ht,VerticalDisk.width_pos i⟩)
  refine ⟨h,?_⟩
  simpa [mulFactor,hi,lo,ord,half,VerticalDisk.factor,VerticalDisk.top,VerticalDisk.ordinate,VerticalDisk.width] using
    VerticalDisk.factor_pos i w.val.1 (VerticalDisk.parameter_bound w.property)

/-- In the chart the zero set and the solid carry their usual circular
markings throughout a neighbourhood of the entire meridian disk. -/
theorem surface_iff {q : Space} (h : q ∈ src i) :
    chart i q ∈ surface g ↔ q.2.1^2+q.2.2^2 = 1 := by
  change level g (chart i q) = 0 ↔ _
  rw [level_chart i h,mul_eq_zero]
  simp [(mul_pos (sq_pos_of_pos h.1.2.2) h.2).ne',sub_eq_zero]

end EmbeddedSurfaces.Geometry.Seed.DiskChart
