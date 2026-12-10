import EmbeddedSurfaces.Surface.FillCircleLift

/-! Relative isotopy of a based circle homeomorphism to one of the two
standard directions. If the antipode is fixed, the isotopy also fixes it. -/
noncomputable section
open Function Set Topology ContinuousMap
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Labels.MarkedCircle
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
def half : C₁ := ((1/2:ℝ):C₁)

theorem neg_half : -half=half := by
  change -((1/2:ℝ):C₁)=_
  rw [←AddCircle.coe_neg]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨-1,by change (-1:ℤ) • (1:ℝ)= -(1/2:ℝ)-1/2; norm_num⟩

theorem dir_zero (b : Bool) : direction b 0=0 := by cases b <;> simp [direction,reversal]
theorem dir_half (b : Bool) : direction b half=half := by cases b; rfl; exact neg_half

private theorem shift {f : C₁≃ₜC₁} (L : ℝ≃ₜℝ) (h0 : L 0=0) (h1 : L 1=1)
    (over : ∀ x, ((L x:ℝ):C₁)=f (x:C₁)) (x : ℝ) (n : ℤ) : L (x+n)=L x+n := by
  have one : (fun y : ℝ => L (y+1))=fun y => L y+1 := by
    apply (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
      (L.continuous.comp (continuous_id.add continuous_const)) (L.continuous.add continuous_const) _ 0
    · simp [h0,h1]
    · funext y
      change ((L (y+1):ℝ):C₁)=((L y+1:ℝ):C₁)
      rw [over,AddCircle.coe_add,AddCircle.coe_add,over]
      rw [show ((1:ℝ):C₁)=0 from AddCircle.coe_period _,add_zero,add_zero]
  have pos (k : ℕ) (y : ℝ) : L (y+k)=L y+k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,←add_assoc,congrFun one,ih,add_assoc]
  cases n with
  | ofNat k => exact pos k x
  | negSucc k =>
    have e := pos (k+1) (x-(k+1:ℕ))
    rw [sub_add_cancel] at e
    push_cast at *
    simp only [←sub_eq_add_neg]
    linarith

private theorem half_fixed {f : C₁≃ₜC₁} (L : ℝ≃ₜℝ) (mono : StrictMono L) (base : L 0=0) (one : L 1=1)
    (over : ∀ x, ((L x:ℝ):C₁)=f (x:C₁)) (h : f half=half) : L (1/2)=1/2 := by
  obtain ⟨n,hn⟩ := QuotientAddGroup.eq_iff_sub_mem.mp ((over (1/2)).trans h)
  change n • (1:ℝ)=L (1/2)-1/2 at hn
  simp only [zsmul_eq_mul,mul_one] at hn
  have lo := mono (show (0:ℝ)<1/2 by norm_num)
  have hi := mono (show (1/2:ℝ)<1 by norm_num)
  rw [base] at lo; rw [one] at hi
  have na : (-1:ℤ)<n := by exact_mod_cast (show (-1:ℝ)<n by linarith)
  have nb : n<(1:ℤ) := by exact_mod_cast (show (n:ℝ)<1 by linarith)
  obtain rfl : n=0 := by omega
  norm_num at hn; linarith

private theorem positive {f : C₁≃ₜC₁} (L : ℝ≃ₜℝ) (inc : StrictMono L) (hz : L 0=0) (ho : L 1=1)
    (over : ∀ x, ((L x:ℝ):C₁)=f (x:C₁)) :
    ∃ A : Family (⊤ : Subgroup (C₁≃ₜC₁)), (A.atTime 0).val=f ∧ A.atTime 1=1 ∧
      (∀ t, (A.atTime t).val 0=0) ∧ (f half=half → ∀ t, (A.atTime t).val half=half) := by
  let D : C(ℝ,ℝ) := ⟨fun x => L x-x,L.continuous.sub continuous_id⟩
  let π : C(ℝ,C₁) := ⟨(↑),AddCircle.continuous_mk' _⟩
  have qu : IsQuotientMap π := QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
  have fac : FactorsThrough D π := by
    intro x y h
    obtain ⟨n,hn⟩:=QuotientAddGroup.eq_iff_sub_mem.mp h
    change n • (1:ℝ)=x-y at hn
    simp only [zsmul_eq_mul,mul_one] at hn
    change L x-x=L y-y
    rw [show x=y+n by linarith,shift L hz ho over]; ring
  let d := qu.lift D fac
  have ed (x : ℝ) : d (x:C₁)=L x-x := DFunLike.congr_fun (qu.lift_comp D fac) x
  let d' : C(I×C₁,ℝ) := ⟨fun s => d s.2,d.continuous.comp continuous_snd⟩
  have inc' (t : I) : StrictMono (fun x : ℝ => x+d' (t,(x:C₁))) := by
    intro x y lt; change x+d (x:C₁)<y+d (y:C₁)
    rw [ed,ed]; linarith [inc lt]
  let H:=Collar.track d' inc'
  let F (t : I) (z : C₁) := (Collar.correction d' 0 (z,t)).1
  have ft (t : I) (z : C₁) : H (0,z,t)=(0,F t z,t) := rfl
  have fc : Continuous (fun q : I×C₁ => F q.1 q.2) := by
    change Continuous (fun q : I×C₁ => q.2 + (((1-q.1.val)*d q.2:ℝ):C₁))
    fun_prop
  have bij (t : I) : Bijective (F t) := by
    constructor
    · intro x y eqn
      have e := H.injective ((ft t x).trans ((congrArg (fun z => ((0:I),z,t)) eqn).trans (ft t y).symm))
      exact congrArg (fun p : I×C₁×I => p.2.1) e
    · intro y
      obtain ⟨⟨t₀,x,t₁⟩,e⟩:=H.surjective (0,y,t)
      have e₀ : t₀=0:=congrArg Prod.fst e
      have e₁ : t₁=t:=congrArg (fun p : I×C₁×I => p.2.2) e
      subst t₀; subst t₁
      exact ⟨x,congrArg (fun p : I×C₁×I => p.2.1) e⟩
  let T := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.prodShear (Equiv.refl I) (fun t => Equiv.ofBijective (F t) (bij t))) (continuous_fst.prodMk fc)
  have Tinv (t : I) (x : C₁) : ((Equiv.ofBijective (F t) (bij t)).symm x)=(T.symm (t,x)).2 := rfl
  let A : Family (⊤ : Subgroup (C₁≃ₜC₁)) :=
    { atTime t:=⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (F t) (bij t)) (fc.comp (continuous_const.prodMk continuous_id)),Subgroup.mem_top _⟩
      forward:=fc
      backward:=continuous_snd.comp T.symm.continuous }
  refine ⟨A,?_,?_,?_,?_⟩
  · ext z
    obtain ⟨x,rfl⟩:=QuotientAddGroup.mk_surjective z
    change (x:C₁) + (((1-(0:ℝ))*d (x:C₁):ℝ):C₁)=f (x:C₁)
    rw [ed,←AddCircle.coe_add,←over]; congr 1; ring
  · apply Subtype.ext; ext z
    change z+(((1-1:ℝ)*d z:ℝ):C₁)=z; simp
  · intro t
    have e : d 0=0 := by simpa [hz] using ed 0
    change 0+(((1-t.val)*d 0:ℝ):C₁)=0; simp [e]
  · intro h t
    have e : d half=0 := by simpa only [half,half_fixed L inc hz ho over h,sub_self] using ed (1/2)
    change half+(((1-t.val)*d half:ℝ):C₁)=half; simp [e]

/-- An isotopy from a point-fixing homeomorphism to identity or the standard
reflection, relative also to the antipode whenever it is fixed. -/
theorem straighten (f : C₁≃ₜC₁) (zero : f 0=0) :
    ∃ (b : Bool) (A : Family (⊤ : Subgroup (C₁≃ₜC₁))), (A.atTime 0).val=f ∧
      (A.atTime 1).val=direction b ∧ (∀ t, (A.atTime t).val 0=0) ∧
      (f half=half → ∀ t, (A.atTime t).val half=half) := by
  obtain ⟨b,L,inc,hz,ho,over⟩:=normalized f zero
  obtain ⟨A,start,finish,z,h⟩:=positive (f:=f.trans (direction b)) L inc hz ho over
  let B:= (Family.constant (H:=(⊤ : Subgroup (C₁≃ₜC₁))) ⟨(direction b).symm,Subgroup.mem_top _⟩).mul A
  have bf (t : I) (v : C₁) : (B.atTime t).val v=(direction b).symm ((A.atTime t).val v) := rfl
  have ds : (direction b).symm=direction b := by cases b <;> rfl
  refine ⟨b,B,?_,?_,?_,?_⟩
  · ext v; rw [bf,start]; exact Homeomorph.symm_apply_apply .. 
  · ext v; rw [bf,finish,ds]; rfl
  · intro t; rw [bf,z,ds,dir_zero]
  · intro hf t
    rw [bf,h (by change direction b (f half)=half; rw [hf,dir_half]),ds,dir_half]

end EmbeddedSurfaces.Geometry.Labels.MarkedCircle
#print axioms EmbeddedSurfaces.Geometry.Labels.MarkedCircle.straighten
