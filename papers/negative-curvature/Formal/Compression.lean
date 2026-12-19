module

public import Formal.LocalTop

@[expose] public section
noncomputable section

namespace Niu

def radial (a : Euc3) (r : ℝ) (hr : 0 < r) : Strip ≃ₜ Strip where
  toFun z := (z.1, a + r • z.2)
  invFun z := (z.1, r⁻¹ • (z.2 - a))
  left_inv z := by simp [inv_smul_smul₀ hr.ne']
  right_inv z := by simp [smul_inv_smul₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def radialConj (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) : Strip ≃ₜ Strip :=
  ((radial a r hr).symm.trans (preferred f)).trans (radial a r hr)

theorem radialConj_apply (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (z : Strip) :
    radialConj f a r hr z =
    let w := preferred f (z.1,r⁻¹ • (z.2-a))
    (w.1, a + r • w.2) := rfl

theorem radialConj_fixed (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (z : Strip)
    (h : r ≤ ‖z.2 - a‖) : radialConj f a r hr z = z := by
  have he : 1 ≤ ‖r⁻¹ • (z.2-a)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      inv_mul_eq_div,one_le_div hr]
    exact h
  change radial a r hr (preferred f ((radial a r hr).symm z)) = z
  rw [preferred_exterior f ((radial a r hr).symm z) he,Homeomorph.apply_symm_apply]

theorem radialConj_compatible (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r)
    (ha : ‖a‖ + r ≤ 1) : StripDescent.Compatible (radialConj f a r hr) where
  fixed z hz := by
    apply radialConj_fixed
    have h : ‖z.2‖ ≤ ‖z.2 - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2 - a) a
    linarith
  shifts x v m := by
    simp only [radialConj_apply,preferred_periodic,Prod.fst_add,Prod.snd_add,add_zero]
    exact Prod.ext rfl (add_zero _).symm

/-- Radial compression into a product tube of center a and radius r. -/
def compress (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) : ↥Rel :=
  StripDescent.rel (radialConj_compatible f a r hr ha)

theorem preferred_compress (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r)
    (ha : ‖a‖ + r ≤ 1) (z : Strip) :
    preferred (compress f a r hr ha) z =
    let w := preferred f (z.1,r⁻¹ • (z.2-a))
    (w.1, a + r • w.2) := by
  rw [compress, StripDescent.preferred_rel]
  rfl

theorem compress_id (f : ↥Rel) (hr : (0:ℝ) < 1) (ha : ‖(0 : Euc3)‖ + 1 ≤ 1) :
    compress f 0 1 hr ha = f := by
  apply preferred_injective
  apply Homeomorph.ext
  intro z
  simp [preferred_compress]

theorem compress_fixed (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1)
    (v : V) (hv : r ≤ ‖v.2.val - a‖) : (compress f a r hr ha).val v = v := by
  obtain ⟨w,rfl⟩ := proj_surjective v
  rw [← proj_liftW]
  apply congrArg proj
  apply inc_injective
  rw [← preferred_inc,compress,StripDescent.preferred_rel]
  exact radialConj_fixed _ _ _ _ _ hv

theorem compress_on (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1)
    (v v' : V) (h₁ : v'.1 = v.1) (h₂ : v'.2.val = a + r • v.2.val) :
    ((compress f a r hr ha).val v').1 = (f.val v).1 ∧
    ((compress f a r hr ha).val v').2.val = a + r • (f.val v).2.val := by
  obtain ⟨w,rfl⟩ := proj_surjective v
  let w' : W := (w.1,v'.2)
  have hh : proj w' = v' := Prod.ext h₁.symm rfl
  have he : inc (liftW (compress f a r hr ha) w') = radial a r hr (inc (liftW f w)) := by
    rw [← preferred_inc,← preferred_inc,compress,StripDescent.preferred_rel]
    change radial a r hr (preferred f ((radial a r hr).symm (inc w'))) = _
    have e : inc w' = radial a r hr (inc w) := Prod.ext rfl h₂
    rw [e, Homeomorph.symm_apply_apply]
  rw [← hh,← proj_liftW,← proj_liftW]
  exact ⟨congrArg (fun p : Strip => (p.1 : Circle1)) he,congrArg Prod.snd he⟩

theorem commute_of_support (f g : ↥Rel)
    (h : ∀ v : V, f.val v = v ∨ g.val v = v) : Commute f g := by
  show f * g = g * f
  apply Subtype.ext
  apply Homeomorph.ext
  intro v
  change f.val (g.val v) = g.val (f.val v)
  rcases h v with hf|hg
  · rw [hf]
    rcases h (g.val v) with h'|h'
    · exact h'
    · rwa [g.val.injective h']
  · rw [hg]
    rcases h (f.val v) with h'|h'
    · rw [f.val.injective h',hg]
    · exact h'.symm

theorem commute_compress_closed (f g : ↥Rel) (x y : Euc3) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hx : ‖x‖ + a ≤ 1) (hy : ‖y‖ + b ≤ 1)
    (hd : Disjoint (Metric.closedBall x a) (Metric.closedBall y b)) :
    Commute (compress f x a ha hx) (compress g y b hb hy) := by
  apply commute_of_support
  intro v
  by_cases h : a ≤ ‖v.2.val - x‖
  · exact Or.inl (compress_fixed _ _ _ _ _ _ h)
  · right
    apply compress_fixed
    by_contra! h'
    refine (Set.disjoint_left.mp hd) (a := v.2.val) ?_ ?_
    · rw [Metric.mem_closedBall,dist_eq_norm]
      exact le_of_not_ge h
    · rw [Metric.mem_closedBall,dist_eq_norm]
      exact h'.le

theorem exists_disjoint_compress (f g : ↥Rel) :
    ∃ x y : Euc3, ∃ a b : ℝ, ∃ ha : 0<a, ∃ hb : 0<b, ∃ hx : ‖x‖ + a ≤ 1, ∃ hy : ‖y‖ + b ≤ 1,
      Disjoint (Metric.closedBall x a) (Metric.closedBall y b) ∧
      Commute (compress f x a ha hx) (compress g y b hb hy) := by
  let y := (1/2 : ℝ) • north.val
  have hn : ‖north.val‖ = 1 := wall_eq (0,north)
  have hy : ‖y‖ = 1/2 := by
    unfold y
    rw [norm_smul, Real.norm_eq_abs, hn, abs_of_pos (by norm_num),mul_one]
  have hd : Disjoint (Metric.closedBall (0:Euc3) (1/8)) (Metric.closedBall y (1/8)) := by
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    rw [Metric.mem_closedBall,dist_zero_right] at h₁
    rw [Metric.mem_closedBall,dist_eq_norm] at h₂
    have h : ‖y‖ ≤ ‖z - y‖ + ‖z‖ := by
      simpa only [sub_add_cancel,norm_sub_rev y] using norm_add_le (y - z) z
    linarith
  refine ⟨0,y,1/8,1/8,by norm_num, by norm_num,by norm_num,by rw [hy]; norm_num,hd,?_⟩
  exact commute_compress_closed f g _ _ _ _ _ _ _ _ hd

theorem compress_inv (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    (compress f a r hr ha)⁻¹ = compress f⁻¹ a r hr ha := by
  apply preferred_injective
  rw [map_inv,compress,compress,StripDescent.preferred_rel,StripDescent.preferred_rel]
  unfold radialConj
  rw [map_inv]
  rfl

theorem compress_joint (f : ↥Rel) (a : unitInterval → Euc3) (r : unitInterval → ℝ)
    (hr : ∀ t, 0 < r t) (ha : ∀ t, ‖a t‖ + r t ≤ 1)
    (hc : Continuous a) (hd : Continuous r) :
    RelJoint (fun t => compress f (a t) (r t) (hr t) (ha t)) := by
  have joint (g : ↥Rel) : Continuous (fun p : unitInterval × V =>
      (compress g (a p.1) (r p.1) (hr p.1) (ha p.1)).val p.2) := by
    apply rel_continuous_of_preferred (f := fun t => compress g (a t) (r t) (hr t) (ha t))
    simp only [preferred_compress]
    have hi : Continuous (fun t => (r t)⁻¹) := hd.inv₀ (fun t => (hr t).ne')
    have hm : Continuous (fun p : unitInterval × Strip =>
        preferred g (p.2.1,(r p.1)⁻¹ • (p.2.2-a p.1))) :=
      (preferred g).continuous.comp' (continuous_snd.fst.prodMk
        ((hi.comp continuous_fst).smul (continuous_snd.snd.sub (hc.comp continuous_fst))))
    exact hm.fst.prodMk ((hc.comp continuous_fst).add ((hd.comp continuous_fst).smul hm.snd))
  refine ⟨joint f, ?_⟩
  change Continuous (fun p : unitInterval × V =>
    ((compress f (a p.1) (r p.1) (hr p.1) (ha p.1))⁻¹).val p.2)
  simp only [compress_inv]
  exact joint f⁻¹

theorem qB_compress (f : ↥Rel) (a : Euc3) (r : ℝ) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    qB (compress f a r hr ha) = qB f := by
  let b : unitInterval → Euc3 := fun t => (t : ℝ) • a
  let s : unitInterval → ℝ := fun t => 1 - (t : ℝ) + t*r
  have hs (t : unitInterval) : 0 < s t := by
    unfold s
    rcases eq_or_lt_of_le t.property.1 with he | ht
    · rw [← he]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hr)
  have hb (t : unitInterval) : ‖b t‖ + s t ≤ 1 := by
    unfold b s
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    nlinarith [mul_le_mul_of_nonneg_left ha t.property.1]
  have hj := compress_joint f b s hs hb (by unfold b; fun_prop) (by unfold s; fun_prop)
  apply Eq.symm
  apply qB_eq_iff.mpr
  refine ⟨fun t => compress f (b t) (s t) (hs t) (hb t),?_,?_,hj⟩
  · simp [b,s,compress_id]
  · simp [b,s]

theorem B_comm (u v : B) : u * v = v * u := by
  obtain ⟨f,rfl⟩ := qB_surjective u
  obtain ⟨g,rfl⟩ := qB_surjective v
  obtain ⟨x,y,a,b,ha,hb,hx,hy,_,h⟩ := exists_disjoint_compress f g
  have e := congrArg qB h.eq
  simpa only [map_mul,qB_compress] using e

instance tubeCommutative : CommGroup B where
  mul_comm := B_comm

end Niu
