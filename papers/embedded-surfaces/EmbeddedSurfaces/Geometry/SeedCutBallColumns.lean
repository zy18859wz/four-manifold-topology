import EmbeddedSurfaces.Geometry.SeedCutBallOpen

/-! A square and the opened planar floor are the same quotient of a
rectangle, collapsing each of its two vertical end intervals to a point. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
open Stretch
def boundFun {g : ℕ} : Option (Fin g) → ℝ → ℝ
  | none => capHeight g
  | some i => fun x => notch |x-center i|
def topHeight (g : ℕ) (x : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Option (Fin g) => boundFun i x)
theorem le_top {g : ℕ} {x y : ℝ} : y≤topHeight g x ↔ y≤capHeight g x ∧ ∀ i : Fin g, y≤notch |x-center i| := by
  simp [topHeight,Option.forall,boundFun]
theorem lt_top {g : ℕ} {x y : ℝ} : y<topHeight g x ↔ y<capHeight g x ∧ ∀ i : Fin g, y<notch |x-center i| := by
  simp [topHeight,Option.forall,boundFun]
theorem top_cont (g : ℕ) : Continuous (topHeight g) := by
  apply Continuous.finset_inf'_apply
  rintro (_|i) _
  · unfold boundFun capHeight outerHeight; fun_prop
  · exact notch_cont.comp (by fun_prop)

theorem opened_iff (g : ℕ) (x y : ℝ) : (x,y) ∈ opened g ↔
    |x|≤radius g ∧ -capHeight g x ≤ y ∧ y≤topHeight g x := by
  simp only [opened,Set.mem_setOf_eq,abs_le,le_top]
  tauto

private theorem cap_pos {g : ℕ} {x : ℝ} (h : |x|<radius g) : 0<capHeight g x := by
  have hr := (sq_lt_sq₀ (abs_nonneg _) (radius_pos g).le).mpr h
  rw [sq_abs] at hr
  exact lt_min (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hr))

theorem gap_pos {g : ℕ} {x : ℝ} (h : |x|<radius g) : -capHeight g x < topHeight g x := by
  have hc := cap_pos h
  refine lt_top.mpr ⟨by linarith,fun i => ?_⟩
  by_cases a : near x i
  · rw [cap_flat i a.le]; unfold notch
    have hr : Real.sqrt (1-|x-center i|^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg |x-center i|]⟩
    linarith [le_max_left 0 (|x-center i|-1)]
  have hf := notch_far (le_of_not_gt a); linarith

theorem gap_tip {g : ℕ} {x : ℝ} (h : |x|=radius g) : capHeight g x=0 ∧ topHeight g x=0 := by
  have eqn := congrArg (fun v : ℝ => v^2) h
  rw [sq_abs] at eqn
  have hc : capHeight g x=0 := by simp [capHeight,outerHeight,eqn]
  refine ⟨hc,le_antisymm (hc ▸ (@le_top g x (topHeight g x)).mp le_rfl |>.1) ?_⟩
  refine le_top.mpr ⟨hc.ge,fun i => ?_⟩
  have nn : ¬near x i := fun a => h.not_lt (near_bound a)
  linarith [notch_far (le_of_not_gt nn)]

abbrev Square := Metric.closedBall (0 : Plane) 1
abbrev Parameters := Bank × Bank

private theorem norm_diamond (a b : ℝ) : ‖((a+b,a-b):Plane)‖=|a|+|b| := by
  change max |a+b| |a-b|=|a|+|b|
  simp only [abs, max_def]
  split_ifs <;> linarith

private def width (p : Parameters) : ℝ := 1-|p.1.val|
private theorem width_nonneg (p : Parameters) : 0≤width p := sub_nonneg.mpr (abs_le.mpr p.1.property)
private def realX {g : ℕ} (p : Parameters) := p.1.val*radius g
private theorem realX_bound (g : ℕ) (p : Parameters) : |realX (g:=g) p| ≤ radius g := by
  rw [realX,abs_mul,abs_of_pos (radius_pos g)]; exact mul_le_of_le_one_left (radius_pos g).le (abs_le.mpr p.1.property)
private theorem realX_tip (g : ℕ) (p : Parameters) : |realX (g:=g) p| = radius g ↔ |p.1.val|=1 := by
  rw [realX,abs_mul,abs_of_pos (radius_pos g)]
  exact (show |p.1.val| *radius g=radius g ↔ |p.1.val| *radius g=1*radius g by rw [one_mul]).trans (mul_left_inj' (radius_pos g).ne')
private def fraction (t : Bank) : ℝ := (t.val+1)/2
private theorem fraction_mem (t : Bank) : 0≤fraction t ∧ fraction t≤1 := by
  unfold fraction; constructor <;> linarith [t.property.1,t.property.2]

private def sqMap : C(Parameters,Square) where
  toFun p := ⟨(p.1.val+width p*p.2.val,p.1.val-width p*p.2.val),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_diamond,abs_mul,abs_of_nonneg (width_nonneg p)]
    have h := mul_le_of_le_one_right (width_nonneg p) (abs_le.mpr p.2.property)
    unfold width at *; linarith⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold width; fun_prop

private def ordinate (g : ℕ) (p : Parameters) :=
  -capHeight g (realX (g:=g) p) + fraction p.2*(topHeight g (realX (g:=g) p)+capHeight g (realX (g:=g) p))

private theorem gap_nonneg (g : ℕ) (p : Parameters) : 0≤topHeight g (realX (g:=g) p)+capHeight g (realX (g:=g) p) := by
  rcases (realX_bound g p).lt_or_eq with h|h
  · linarith [gap_pos h]
  · obtain ⟨a,b⟩ := gap_tip h; rw [a,b]; norm_num

private def columnMap (g : ℕ) : C(Parameters,opened g) where
  toFun p := ⟨(realX (g:=g) p,ordinate g p),by
    have h := gap_nonneg g p
    have f := fraction_mem p.2
    apply (opened_iff ..).mpr; refine ⟨realX_bound g p,?_,?_⟩ <;> unfold ordinate
    · linarith [mul_nonneg f.1 h]
    · linarith [mul_le_of_le_one_left h f.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; unfold ordinate realX fraction capHeight outerHeight
    have ht := top_cont g; fun_prop

private theorem sq_surj : Surjective sqMap := by
  rintro ⟨⟨a,b⟩,h⟩
  let x := (a+b)/2
  let v := (a-b)/2
  have e : (x+v,x-v)=(a,b) := by dsimp [x,v]; congr 1 <;> ring
  rw [Metric.mem_closedBall,dist_zero_right,←e,norm_diamond] at h
  have hx : |x|≤1 := by linarith [abs_nonneg v]
  obtain ⟨t,ht⟩ : ∃ t : Bank, (1-|x|)*t.val=v := by
    rcases hx.lt_or_eq with lt|eqn
    · have hp : 0<1-|x| := by linarith
      refine ⟨⟨v/(1-|x|),abs_le.mp ?_⟩,mul_div_cancel₀ v hp.ne'⟩
      rw [abs_div,abs_of_pos hp,div_le_one hp]; linarith
    · exact ⟨⟨0,by constructor <;> norm_num⟩,by rw [mul_zero]; exact (abs_eq_zero.mp (by linarith [abs_nonneg v])).symm⟩
  refine ⟨(⟨x,abs_le.mp hx⟩,t),Subtype.ext ?_⟩
  change (x+(1-|x|)*t.val,x-(1-|x|)*t.val)=(a,b)
  rw [ht,e]

private theorem column_surj (g : ℕ) : Surjective (columnMap g) := by
  rintro ⟨⟨X,y⟩,h⟩
  obtain ⟨hx,lo,hi⟩ := (opened_iff g X y).mp h
  have hr := radius_pos g
  let x : Bank := ⟨X/radius g,abs_le.mp (by rw [abs_div,abs_of_pos hr,div_le_one hr]; exact hx)⟩
  have ex : x.val*radius g=X := div_mul_cancel₀ _ hr.ne'
  obtain ⟨t,ht⟩ : ∃ t : Bank, -capHeight g X + fraction t*(topHeight g X+capHeight g X)= y := by
    rcases hx.lt_or_eq with lt|eqn
    · have hp : 0<topHeight g X+capHeight g X := by linarith [gap_pos lt]
      let z := (y+capHeight g X)/(topHeight g X+capHeight g X)
      have hz : 0≤z := div_nonneg (by linarith) hp.le
      have hz' : z≤1 := (div_le_one hp).mpr (by linarith)
      refine ⟨⟨2*z-1,by constructor <;> linarith⟩,?_⟩
      change -_+((2*z-1+1)/2)*_=y
      rw [show (2*z-1+1)/2=z by ring,show z*(topHeight g X+capHeight g X)=y+capHeight g X from div_mul_cancel₀ _ hp.ne']
      ring
    · obtain ⟨a,b⟩ := gap_tip eqn; rw [a] at lo; rw [b] at hi; exact ⟨⟨0,by constructor <;> norm_num⟩,by rw [a,b]; simp; linarith⟩
  refine ⟨(x,t),Subtype.ext ?_⟩
  change (x.val*radius g,-capHeight g (x.val*radius g)+fraction t*(topHeight g (x.val*radius g)+capHeight g (x.val*radius g)))=(X,y)
  rw [ex,ht]

private theorem same (g : ℕ) (p q : Parameters) : sqMap p=sqMap q ↔ columnMap g p=columnMap g q := by
  obtain ⟨x,t⟩ := p; obtain ⟨x',t'⟩ := q
  have eqX : x.val*radius g=x'.val*radius g ↔ x=x' := by
    rw [mul_left_inj' (radius_pos g).ne']; exact Subtype.val_inj
  have A : sqMap (x,t)=sqMap (x',t') ↔ x=x' ∧ ((1-|x.val|)*t.val=(1-|x'.val|)*t'.val) := by
    rw [Subtype.ext_iff,Prod.ext_iff]
    change (x.val+(1-|x.val|)*t.val=x'.val+(1-|x'.val|)*t'.val ∧ x.val-(1-|x.val|)*t.val=x'.val-(1-|x'.val|)*t'.val) ↔ _
    rw [←Subtype.val_inj]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  rw [A]
  conv_rhs => rw [Subtype.ext_iff,Prod.ext_iff]
  change _ ↔ x.val*radius g=x'.val*radius g ∧ ordinate g (x,t)=ordinate g (x',t')
  rw [eqX]
  apply and_congr_right; rintro rfl
  by_cases h : |x.val|=1
  · have ⟨a,b⟩ := gap_tip ((realX_tip g (x,t)).mpr h)
    simp [h,ordinate,realX] at *
    grind
  have lt := (realX_bound g (x,t)).lt_of_ne (fun e => h ((realX_tip g _).mp e))
  have gap : 0<topHeight g (realX (g:=g) (x,t))+capHeight g (realX (g:=g) (x,t)) := by linarith [gap_pos lt]
  change (1-|x.val|)*t.val=(1-|x.val|)*t'.val ↔
    -_+fraction t*(topHeight g (realX (g:=g) (x,t))+capHeight g (realX (g:=g) (x,t))) =
    -_+fraction t'*(topHeight g (realX (g:=g) (x,t))+capHeight g (realX (g:=g) (x,t)))
  dsimp only [realX] at gap ⊢
  rw [mul_right_inj' (sub_ne_zero.mpr (Ne.symm h)),add_right_inj,mul_left_inj' gap.ne']
  unfold fraction; constructor <;> intro e <;> linarith

private def chart : (g : ℕ) → Square ≃ₜ opened g := fun g => by
  let q : IsQuotientMap sqMap := IsQuotientMap.of_surjective_continuous sq_surj sqMap.continuous
  let f := columnMap g
  let fact : Function.FactorsThrough f sqMap := fun a b e => (same g a b).mp e
  let k := q.lift f fact
  have ev (p : Parameters) : k (sqMap p)=f p := DFunLike.congr_fun (q.lift_comp f fact) p
  have inj : Injective k := by
    intro x y e; obtain ⟨a,rfl⟩ := sq_surj x; obtain ⟨b,rfl⟩ := sq_surj y
    exact (same g a b).mpr ((ev a).symm.trans (e.trans (ev b)))
  have surj : Surjective k := by
    intro x; obtain ⟨p,rfl⟩ := column_surj g x; exact ⟨_,ev p⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨inj,surj⟩) k.continuous

private theorem chart_eval (g : ℕ) (p : Parameters) : chart g (sqMap p)=columnMap g p :=
  DFunLike.congr_fun ((IsQuotientMap.of_surjective_continuous sq_surj sqMap.continuous).lift_comp (columnMap g) (fun a b e => (same g a b).mp e)) p

def floorDisk (g : ℕ) : floor g ≃ₜ Square := ((capEquiv g).trans (openEquiv g)).trans (chart g).symm

theorem strict_of_interior {g : ℕ} (p : opened g) (h : ‖((chart g).symm p).val‖<1) :
    |p.val.1|<radius g ∧ -capHeight g p.val.1<p.val.2 ∧ p.val.2<topHeight g p.val.1 := by
  obtain ⟨a,ea⟩ := sq_surj ((chart g).symm p)
  have eb : columnMap g a=p := (chart_eval g a).symm.trans (by rw [ea]; simp)
  rw [←ea] at h
  change ‖(a.1.val+width a*a.2.val,a.1.val-width a*a.2.val)‖<1 at h
  rw [norm_diamond,abs_mul,abs_of_nonneg (width_nonneg a)] at h
  have hx : |a.1.val|<1 := by linarith [mul_nonneg (width_nonneg a) (abs_nonneg a.2.val)]
  have ht : |a.2.val|<1 := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left hn (width_nonneg a)
    unfold width at *; linarith
  have lt : |realX (g:=g) a|<radius g := by
    rw [realX,abs_mul,abs_of_pos (radius_pos g)]; nlinarith only [mul_pos (sub_pos.mpr hx) (radius_pos g)]
  have gap : 0<topHeight g (realX (g:=g) a)+capHeight g (realX (g:=g) a) := by linarith [gap_pos lt]
  have fr : 0<fraction a.2 ∧ fraction a.2<1 := by
    obtain ⟨ta,tb⟩ := abs_lt.mp ht; unfold fraction; constructor <;> linarith
  rw [←eb]
  refine ⟨lt,?_,?_⟩
  change -capHeight g (realX (g:=g) a) < -capHeight g (realX (g:=g) a)+fraction a.2*(topHeight g (realX (g:=g) a)+capHeight g (realX (g:=g) a))
  · linarith [mul_pos fr.1 gap]
  · change -capHeight g (realX (g:=g) a)+fraction a.2*(topHeight g (realX (g:=g) a)+capHeight g (realX (g:=g) a))<topHeight g (realX (g:=g) a)
    linarith [mul_lt_of_lt_one_left gap fr.2]

theorem norm_lt_of_strict {g : ℕ} (p : opened g) (hx : |p.val.1|<radius g)
    (lo : -capHeight g p.val.1<p.val.2) (hi : p.val.2<topHeight g p.val.1) :
    ‖((chart g).symm p).val‖<1 := by
  obtain ⟨a,rfl⟩ := column_surj g p
  rw [←chart_eval,Homeomorph.symm_apply_apply]
  change |realX (g:=g) a|<radius g at hx
  have ax : |a.1.val|<1 := (abs_le.mpr a.1.property).lt_of_ne (fun eqn => hx.ne ((realX_tip g a).mpr eqn))
  change -capHeight g (realX (g:=g) a)<ordinate g a at lo
  change ordinate g a<topHeight g (realX (g:=g) a) at hi
  have at' : |a.2.val|<1 := by
    apply (abs_le.mpr a.2.property).lt_of_ne
    intro e; rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at e
    rcases e with eqn|eqn
    · unfold ordinate fraction at hi; rw [eqn] at hi; linarith
    · unfold ordinate fraction at lo; rw [eqn] at lo; linarith
  change ‖(a.1.val+width a*a.2.val,a.1.val-width a*a.2.val)‖<1
  rw [norm_diamond,abs_mul,abs_of_nonneg (width_nonneg a)]
  have k := mul_lt_of_lt_one_right (sub_pos.mpr ax) at'
  unfold width; linarith

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.floorDisk
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.strict_of_interior
