import EmbeddedSurfaces.Geometry.SeedCutBall

/-! Straightening one circular hole and its two slit banks in each horizontal
section, by an increasing linear stretch supported within distance 3/2. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall.Stretch
local notation "B" => (3/2:ℝ)

def root (y : ℝ) := Real.sqrt (1-(height y)^2)
def outerWidth (y : ℝ) := 1+y/8
def coeff (y : ℝ) := (max 1 y / 8 + height y / (1+root y))/(B-root y)
def rate (y : ℝ) := height y * coeff y
def distMap (y r : ℝ) := r+rate y*max 0 (B-r)
def singleShift (c x y u : ℝ) := u*coeff y*max 0 (B-|x-c|)
def notch (r : ℝ) := 8*max 0 (r-1) - Real.sqrt (1-r^2)
def Valid (c x y u : ℝ) := |u|=height y ∧ 0≤(x-c)*u

private theorem root_range (y : ℝ) : 0 ≤ root y ∧ root y ≤ 1 := by
  constructor
  · exact Real.sqrt_nonneg _
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨zero_le_one,by nlinarith [sq_nonneg (height y)]⟩

theorem coeff_cont : Continuous coeff := by
  unfold coeff
  have cr : Continuous root := by unfold root height; fun_prop
  have ch : Continuous height := by unfold height; fun_prop
  fun_prop (disch := intro y; first | linarith [(root_range y).1] | linarith [(root_range y).2])

private theorem height_sq (y : ℝ) : root y ^ 2 = 1 - (height y)^2 := by
  apply Real.sq_sqrt
  have h := (sq_le_sq₀ (height_mem y).1 (show (0:ℝ)≤1 from zero_le_one)).mpr (height_mem y).2
  nlinarith

private theorem rate_width {y : ℝ} (hy : 0<y) :
    rate y * (B-root y) = outerWidth y-root y := by
  have h₁ : 1+root y ≠ 0 := by linarith [(root_range y).1]
  have h₂ : B-root y ≠ 0 := by linarith [(root_range y).2]
  have hp : height y * max 1 y = y := by
    unfold height; rw [max_eq_right hy.le]
    rcases le_total y 1 with h|h <;> simp [min_eq_right h,min_eq_left h,max_eq_right h,max_eq_left h]
  unfold rate coeff outerWidth
  rw [mul_assoc,div_mul_cancel₀ _ h₂]
  field_simp [h₁]
  nlinarith only [height_sq y, hp,congrArg (fun z : ℝ => z*root y) hp]

private theorem rate_mem {y : ℝ} (hy : y≤2) : 0 ≤ rate y ∧ rate y < 1 := by
  by_cases hp : 0<y
  · have eqn := rate_width hp
    have hw := root_range y
    have den : 0 < B-root y := by linarith
    have h : rate y = (outerWidth y - root y)/(B-root y) := (eq_div_iff den.ne').mpr eqn
    rw [h]; unfold outerWidth; exact ⟨div_nonneg (by linarith) den.le,(div_lt_one den).mpr (by linarith)⟩
  · simp [rate,height_zero (le_of_not_gt hp)]

private theorem distMap_strict {y : ℝ} (hy : y≤2) : StrictMono (distMap y) := by
  intro x z hxz
  have h := rate_mem hy
  unfold distMap
  rcases le_or_gt z B with hz|hz
  · rw [max_eq_right (sub_nonneg.mpr (hxz.le.trans hz)),max_eq_right (sub_nonneg.mpr hz)]
    nlinarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr hxz)]
  rw [max_eq_left (sub_nonpos.mpr hz.le),mul_zero,add_zero]
  by_cases hx : B≤x
  · simpa [max_eq_left (sub_nonpos.mpr hx)] using hxz
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hx))]
  nlinarith only [hz, mul_pos (sub_pos.mpr h.2) (sub_pos.mpr (lt_of_not_ge hx))]

private theorem distMap_root {y : ℝ} (hy : 0<y) : distMap y (root y) = outerWidth y := by
  unfold distMap; rw [max_eq_right (by linarith [(root_range y).2] : 0≤B-root y),rate_width hy]; ring

private theorem distMap_nonneg {y r : ℝ} (hy : y≤2) (hr : 0≤r) : 0≤distMap y r :=
  add_nonneg hr (mul_nonneg (rate_mem hy).1 (le_max_left ..))
private theorem distMap_edge (y : ℝ) : distMap y B = B := by simp [distMap]
private theorem distMap_preimage {y : ℝ} (hy : y≤2) (R : ℝ) : ∃ r, distMap y r=R := by
  by_cases hr : B≤R
  · exact ⟨R,by simp [distMap,max_eq_left (sub_nonpos.mpr hr)]⟩
  let a := rate y
  have ha : 0<1-a := sub_pos.mpr (rate_mem hy).2
  let r := (R-a*B)/(1-a)
  have he : r*(1-a)=R-a*B := by dsimp [r]; field_simp
  have hr' : r ≤ B := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [le_of_not_ge hr]
  refine ⟨r,?_⟩; unfold distMap; rw [max_eq_right (sub_nonneg.mpr hr')]
  change r+a*(B-r)=R; nlinarith only [he]

theorem notch_cont : Continuous notch := by unfold notch; fun_prop

theorem notch_far {r : ℝ} (hr : B≤r) : 2≤notch r := by
  have h : 1-r^2≤0 := by nlinarith [sq_nonneg (r-1)]
  simp only [notch,max_eq_right (by linarith : 0≤r-1),Real.sqrt_eq_zero_of_nonpos h,sub_zero]
  linarith

private theorem upper_notch {y r : ℝ} (hy : 0<y) (hr : 0≤r) :
    y≤notch r ↔ outerWidth y≤r := by
  unfold notch outerWidth
  rcases le_or_gt r 1 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,zero_sub]
    constructor <;> intro z <;> linarith [Real.sqrt_nonneg (1-r^2)]
  · rw [max_eq_right (sub_nonneg.mpr h.le),Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (r-1)]),sub_zero]
    constructor <;> intro z <;> linarith

private theorem lower_notch {y r : ℝ} (hy : y≤0) (hr : 0≤r) :
    y≤notch r ↔ 0≤r^2+y^2-1 := by
  unfold notch
  rcases le_or_gt r 1 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,zero_sub,le_neg,Real.sqrt_le_iff]
    constructor
    · rintro ⟨_,z⟩; nlinarith only [z]
    · intro z; exact ⟨by linarith,by nlinarith only [z]⟩
  · have hs : 1≤r^2 := by nlinarith [sq_nonneg (r-1)]
    rw [max_eq_right (sub_nonneg.mpr h.le),Real.sqrt_eq_zero_of_nonpos (by linarith),sub_zero]
    exact iff_of_true (by linarith) (by linarith [sq_nonneg y])

private theorem old_range {y r : ℝ} (hy : 0<y) (hr : 0≤r) :
    root y ≤ r ↔ 0≤r^2+y^2-1 := by
  unfold root
  rcases le_or_gt y 1 with h|h
  · rw [show height y=y from min_eq_right (by simpa [max_eq_right hy.le] using h) |>.trans (max_eq_right hy.le),
      Real.sqrt_le_iff]
    constructor
    · rintro ⟨_,z⟩; linarith
    · exact fun z => ⟨hr,by linarith⟩
  · have hs : 1≤y^2 := by nlinarith [sq_nonneg (y-1)]
    simp [height_one h.le,hr,show 0≤r^2+y^2-1 by linarith [sq_nonneg r]]

private theorem sides {x c y u : ℝ} (v : Valid c x y u) :
    (x-c=|x-c| ∧ u=height y) ∨ (x-c= -|x-c| ∧ u= -height y) := by
  rcases lt_trichotomy x c with h|h|h
  · have hu := nonpos_of_mul_nonneg_right v.2 (sub_neg.mpr h)
    exact Or.inr ⟨by rw [abs_of_neg (sub_neg.mpr h),neg_neg],by have e := v.1; rw [abs_of_nonpos hu] at e; linarith⟩
  · subst c; rcases le_or_gt 0 u with h|h
    · exact Or.inl ⟨by simp,(abs_of_nonneg h).symm.trans v.1⟩
    · exact Or.inr ⟨by simp,by have e := v.1; rw [abs_of_neg h] at e; linarith⟩
  · have hu := nonneg_of_mul_nonneg_right v.2 (sub_pos.mpr h)
    exact Or.inl ⟨(abs_of_pos (sub_pos.mpr h)).symm,(abs_of_nonneg hu).symm.trans v.1⟩

private theorem imageSides {x c y u : ℝ} (v : Valid c x y u) :
    (x+singleShift c x y u-c = distMap y |x-c| ∧ x-c=|x-c| ∧ u=height y) ∨
    (x+singleShift c x y u-c = -distMap y |x-c| ∧ x-c= -|x-c| ∧ u= -height y) := by
  rcases sides v with h|h
  · refine Or.inl ⟨?_,h⟩; unfold singleShift distMap rate; rw [h.2]; linarith only [h.1]
  · refine Or.inr ⟨?_,h⟩; unfold singleShift distMap rate; rw [h.2]; ring_nf at *; linarith only [h.1]

theorem image_dist {x c y u : ℝ} (hy : y≤2) (v : Valid c x y u) :
    |x+singleShift c x y u-c| = distMap y |x-c| := by
  rcases imageSides v with h|h <;> rw [h.1] <;> simp [abs_of_nonneg (distMap_nonneg hy (abs_nonneg _))]

theorem in_support {x c y u : ℝ} (hy : y≤2) (v : Valid c x y u) :
    |x+singleShift c x y u-c| < B ↔ |x-c| < B := by
  rw [image_dist hy v]
  calc
    distMap y |x-c| < B ↔ distMap y |x-c| < distMap y B := by rw [distMap_edge]
    _ ↔ _ := (distMap_strict hy).lt_iff_lt

theorem off_support {c x : ℝ} (h : B ≤ |x-c|) (y u : ℝ) : singleShift c x y u=0 := by
  simp [singleShift,max_eq_left (sub_nonpos.mpr h)]

theorem image_notch {x c y u : ℝ} (hy : y≤2) (v : Valid c x y u)
    (ho : 0 ≤ (x-c)^2+y^2-1) : y≤notch |x+singleShift c x y u-c| := by
  rw [image_dist hy v]
  by_cases hp : 0<y
  · apply (upper_notch hp (distMap_nonneg hy (abs_nonneg _))).2
    rw [←distMap_root hp]; apply (distMap_strict hy).monotone
    apply (old_range hp (abs_nonneg _)).2; simpa [sq_abs] using ho
  · have hn : y≤0 := le_of_not_gt hp
    simpa [distMap,rate,height_zero hn,sq_abs] using (lower_notch hn (abs_nonneg (x-c))).2 (by simpa using ho)

theorem code_unique {x c y u v : ℝ} (h : x ≠ c) (a : Valid c x y u)
    (b : Valid c x y v) : u = v := by
  rcases sides a with a|a <;> rcases sides b with b|b
  · exact a.2.trans b.2.symm
  · exact (h (by linarith [a.1,b.1])).elim
  · exact (h (by linarith [a.1,b.1])).elim
  · exact a.2.trans b.2.symm

theorem code_exists (x c y : ℝ) : ∃ u : Bank, Valid c x y u := by
  by_cases h : c≤x
  · exact ⟨⟨height y, by have k := height_mem y; constructor <;> linarith [k.1,k.2]⟩,
      abs_of_nonneg (height_mem y).1, mul_nonneg (sub_nonneg.mpr h) (height_mem y).1⟩
  exact ⟨⟨-height y, by have k := height_mem y; constructor <;> linarith [k.1,k.2]⟩,
    by simpa using abs_of_nonneg (height_mem y).1,
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg_nonpos.mpr (height_mem y).1)⟩

theorem injective {c x x' y u v : ℝ} (hy : y≤2) (a : Valid c x y u) (b : Valid c x' y v)
    (ho : 0≤(x-c)^2+y^2-1) (eqn : x+singleShift c x y u=x'+singleShift c x' y v) :
    x=x' ∧ u=v := by
  have hr : |x-c| = |x'-c| :=
    (distMap_strict hy).injective ((image_dist hy a).symm.trans (eqn ▸ image_dist hy b))
  by_cases hp : 0<y
  · have lo := (old_range hp (abs_nonneg (x-c))).2 (by simpa using ho)
    have hpos : 0<distMap y |x-c| := lt_of_lt_of_le (by rw [distMap_root hp]; unfold outerWidth; linarith)
      ((distMap_strict hy).monotone lo)
    rcases imageSides a with a|a <;> rcases imageSides b with b|b
    all_goals rw [←hr] at b
    all_goals constructor <;> linarith [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  have eu : u=0 := abs_eq_zero.mp (a.1.trans (height_zero (le_of_not_gt hp)))
  have ev : v=0 := abs_eq_zero.mp (b.1.trans (height_zero (le_of_not_gt hp)))
  exact ⟨by simpa [eu,ev,singleShift] using eqn,eu.trans ev.symm⟩

theorem preimage {c X y : ℝ} (hy : y≤2) (hh : y≤notch |X-c|) :
    ∃ (x : ℝ) (u : Bank), Valid c x y u ∧ 0≤(x-c)^2+y^2-1 ∧ x+singleShift c x y u=X := by
  by_cases hp : 0<y
  · obtain ⟨r,hr⟩ := distMap_preimage hy |X-c|
    have k := (upper_notch hp (abs_nonneg _)).mp hh
    have lo : root y≤r := (distMap_strict hy).le_iff_le.mp (by rw [distMap_root hp,hr]; exact k)
    have nn := (root_range y).1.trans lo
    have ho := (old_range hp nn).mp lo
    have hu := height_mem y
    by_cases h : c≤X
    · refine ⟨c+r,⟨height y,by constructor <;> linarith [hu.1,hu.2]⟩,⟨abs_of_nonneg hu.1,?_⟩,?_,?_⟩
      · simpa using mul_nonneg nn hu.1
      · simpa using ho
      · simp only [singleShift,add_sub_cancel_left,abs_of_nonneg nn]
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hr
        unfold distMap rate at hr; linarith only [hr]
    · refine ⟨c-r,⟨-height y,by constructor <;> linarith [hu.1,hu.2]⟩,⟨by simpa using abs_of_nonneg hu.1,?_⟩,?_,?_⟩
      · simpa using mul_nonneg nn hu.1
      · simpa using ho
      · simp only [singleShift,sub_sub_cancel_left,abs_neg,abs_of_nonneg nn]
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))] at hr
        unfold distMap rate at hr; ring_nf at *; linarith only [hr]
  have hn := le_of_not_gt hp
  refine ⟨X,⟨0,by constructor <;> norm_num⟩,⟨by simp [height_zero hn],by simp⟩,?_,by simp [singleShift]⟩
  simpa using (lower_notch hn (abs_nonneg _)).mp hh

theorem boundary_notch {x c y u : ℝ} (hy : y≤2) (v : Valid c x y u)
    (eqn : (x-c)^2+y^2-1=0) : y=notch |x+singleShift c x y u-c| := by
  rw [image_dist hy v]
  have hY : y^2≤1 := by nlinarith [sq_nonneg (x-c)]
  have h₂ : |y|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; exact hY)
  by_cases hp : 0<y
  · have hg : height y=y := by unfold height; rw [max_eq_right hp.le,min_eq_right (abs_le.mp h₂).2]
    have er : |x-c|=root y := (sq_eq_sq₀ (abs_nonneg _) (root_range y).1).mp (by rw [sq_abs,height_sq,hg]; linarith)
    rw [er,distMap_root hp]; unfold outerWidth notch
    have he : 0≤1+y/8-1 := by linarith
    rw [max_eq_right he,Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (y/8)])]; ring
  · have hn := le_of_not_gt hp
    have hr : |x-c|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg y])
    simp only [distMap,rate,height_zero hn,zero_mul,add_zero,notch,max_eq_left (sub_nonpos.mpr hr),mul_zero,zero_sub,sq_abs]
    rw [show 1-(x-c)^2=y^2 by linarith,Real.sqrt_sq_eq_abs,abs_of_nonpos hn,neg_neg]

theorem distance_root {y : ℝ} (hy : 0<y) : distMap y (root y)=outerWidth y := distMap_root hy

theorem bank_notch {c y u : ℝ} (hy : y≤2) (vc : Valid c c y u) (h : 1≤y) :
    y=notch |c+singleShift c c y u-c| := by
  have hp : 0<y := zero_lt_one.trans_le h
  have zero : root y=0 := by simp [root,height_one h]
  rw [image_dist hy vc,sub_self,abs_zero,←zero,distMap_root hp]; unfold outerWidth notch
  have he : 0≤1+y/8-1 := by linarith
  rw [max_eq_right he,Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (y/8)])]; ring

theorem image_notch_strict {c x y u : ℝ} (hy : y≤2) (v : Valid c x y u)
    (ho : 0<(x-c)^2+y^2-1) (slit : x≠c ∨ y<1) : y<notch |x+singleShift c x y u-c| := by
  rw [image_dist hy v]
  by_cases h : 0<y
  · have hr : root y < |x-c| := by
      rcases le_or_gt y 1 with h1|h1
      · have e : height y=y := by simp [height,max_eq_right h.le,min_eq_right h1]
        apply (sq_lt_sq₀ (root_range y).1 (abs_nonneg _)).mp
        rw [height_sq,e,sq_abs]; linarith
      · rcases slit with e|e
        · simp [root,height_one h1.le,abs_pos.mpr (sub_ne_zero.mpr e)]
        · linarith
    have far := (distMap_strict hy) hr
    rw [distMap_root h] at far
    have z := distMap y |x-c|
    unfold outerWidth at far
    have hp : 1<distMap y |x-c| := by linarith
    unfold notch
    rw [max_eq_right (sub_nonneg.mpr hp.le),Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (distMap y |x-c|-1)])]
    linarith
  have hn := le_of_not_gt h
  rw [show distMap y |x-c|=|x-c| by simp [distMap,rate,height_zero hn]]
  by_cases z : |x-c|≤1
  · unfold notch; rw [max_eq_left (sub_nonpos.mpr z),mul_zero,zero_sub,lt_neg]
    have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr z; rw [sq_abs,one_pow] at hs
    rw [Real.sqrt_lt (by rw [sq_abs]; linarith) (neg_nonneg.mpr hn),sq_abs,neg_sq]; linarith
  · have hp : 1 < |x-c| := lt_of_not_ge z
    unfold notch; rw [max_eq_right (sub_nonneg.mpr hp.le),Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (|x-c|-1)])]; linarith

end EmbeddedSurfaces.Geometry.Seed.CutBall.Stretch
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.Stretch.injective
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.Stretch.preimage
