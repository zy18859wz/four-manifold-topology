import EmbeddedSurfaces.Geometry.SeedDisks

/-! A reflection-symmetric, compactly supported radial homeomorphism
turning the round closed disk in a marked face into a square. -/
noncomputable section
open Set Topology Function Filter
namespace EmbeddedSurfaces.Geometry.Seed.FaceSquare

private def box (z : ℂ) := max |z.re| |z.im|
private theorem box_nn (z : ℂ) : 0≤box z := (abs_nonneg _).trans (le_max_left ..)
private theorem box_pos {z : ℂ} (h : z≠0) : 0<box z := by
  apply (box_nn z).lt_of_ne; intro eqn; apply h; apply Complex.ext
  · apply abs_eq_zero.mp; exact le_antisymm ((le_max_left ..).trans_eq eqn.symm) (abs_nonneg _)
  · apply abs_eq_zero.mp; exact le_antisymm ((le_max_right ..).trans_eq eqn.symm) (abs_nonneg _)
private theorem box_le (z : ℂ) : box z≤‖z‖ := max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
private theorem norm_le (z : ℂ) : ‖z‖≤2*box z := by
  have h := Complex.norm_le_abs_re_add_abs_im z; unfold box
  linarith [le_max_left |z.re| |z.im|,le_max_right |z.re| |z.im|]

private def gain (z : ℂ) := max 1 (‖z‖/box z)
private theorem gain_mem (z : ℂ) : gain z∈Icc (1:ℝ) 2 := by
  refine ⟨le_max_left ..,max_le (by norm_num) ?_⟩
  by_cases h : z=0
  · simp [h,box]
  exact (div_le_iff₀ (box_pos h)).mpr (norm_le z)

private theorem box_scale {t : ℝ} (ht : 0≤t) (z : ℂ) : box (t • z)=t*box z := by
  simp [box,Complex.real_smul,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]
private theorem gain_scale {t : ℝ} (ht : 0<t) (z : ℂ) : gain (t • z)=gain z := by
  rw [gain,gain,norm_smul,Real.norm_eq_abs,abs_of_pos ht,box_scale ht.le]
  by_cases h : z=0
  · simp [h,box]
  rw [mul_div_mul_left _ _ ht.ne']

private def radius (a r : ℝ) := max r (min (a*r) ((3*(a-1)+(3-a)*r)/2))
private theorem r_small {a r : ℝ} (a1 : 1≤a) (r0 : 0≤r) (r1 : r≤1) : radius a r=a*r := by
  unfold radius
  rw [min_eq_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr r1)] : a*r≤_),max_eq_right (by nlinarith only [mul_nonneg (sub_nonneg.mpr a1) r0])]
private theorem r_large {a r : ℝ} (a1 : 1≤a) (hr : 3≤r) : radius a r=r := by
  apply max_eq_left; apply min_le_of_right_le
  nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr hr)]
private theorem r_mono {a : ℝ} (ha : a∈Icc (1:ℝ) 2) : StrictMono (radius a) := by
  intro x y h
  apply max_lt_max h; apply min_lt_min
  · exact mul_lt_mul_of_pos_left h (zero_lt_one.trans_le ha.1)
  · have k := mul_lt_mul_of_pos_left h (show 0<3-a by linarith [ha.2])
    linarith
private theorem r_range {a r : ℝ} (ha : a∈Icc (1:ℝ) 2) (hr : 0≤r) : r≤radius a r ∧ radius a r≤2*r :=
  ⟨le_max_left ..,max_le (by linarith) ((min_le_left ..).trans (mul_le_mul_of_nonneg_right ha.2 hr))⟩

private def act (z : ℂ) := (radius (gain z) ‖z‖/‖z‖) • z
private theorem act_norm (z : ℂ) : ‖act z‖=radius (gain z) ‖z‖ := by
  by_cases e : z=0
  · simp [e,act,r_small (gain_mem _).1]
  have hn := norm_pos_iff.mpr e; have h := (r_range (gain_mem z) hn.le).1
  rw [act,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (hn.trans_le h) hn),div_mul_cancel₀ _ hn.ne']
private theorem act_gain (z : ℂ) : gain (act z)=gain z := by
  by_cases e : z=0
  · simp [e,act]
  exact gain_scale (div_pos ((norm_pos_iff.mpr e).trans_le (r_range (gain_mem _) (norm_nonneg _)).1) (norm_pos_iff.mpr e)) z
private theorem act_fixed {z : ℂ} (hz : 3≤‖z‖) : act z=z := by
  rw [act,r_large (gain_mem z).1 hz,div_self (by linarith : ‖z‖≠0),one_smul]

private theorem act_cont : Continuous act := by
  apply continuous_iff_continuousAt.mpr
  intro z; by_cases h : z=0
  · subst z; change Tendsto _ (𝓝 0) (𝓝 (act 0))
    rw [show act 0=0 by simp [act]]
    apply squeeze_zero_norm (a := fun x : ℂ => 2*‖x‖)
    · intro x; rw [act_norm]; exact (r_range (gain_mem _) (norm_nonneg _)).2
    · have c : Continuous (fun x : ℂ => 2*‖x‖) := by fun_prop
      simpa using c.tendsto (0:ℂ)
  · have b : Continuous box := by unfold box; fun_prop
    have G : ContinuousAt gain z := continuousAt_const.max
      (continuous_norm.continuousAt.div b.continuousAt (box_pos h).ne')
    have R : ContinuousAt (fun x : ℂ => radius (gain x) ‖x‖) z := by unfold radius; fun_prop
    exact (R.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr h)).smul continuousAt_id

private theorem act_inj : Injective act := by
  intro z w e
  have gg : gain z=gain w := (act_gain z).symm.trans ((congrArg gain e).trans (act_gain w))
  have n := congrArg norm e; rw [act_norm,act_norm,gg] at n
  have eqn := (r_mono (gain_mem w)).injective n
  by_cases h : w=0
  · simpa [h] using eqn
  have hw := norm_pos_iff.mpr h
  have c := div_pos (hw.trans_le (r_range (gain_mem w) hw.le).1) hw
  unfold act at e; rw [gg,eqn] at e
  exact (smul_right_injective _ c.ne') e

private theorem act_surj : Surjective act := by
  intro z; by_cases h : z=0
  · exact ⟨0,by simp [h,act]⟩
  let a := gain z
  let M := max 3 ‖z‖
  have ha := gain_mem z
  have hz := norm_pos_iff.mpr h
  have r0 := r_small (r:=0) ha.1 le_rfl (by norm_num)
  have rM : radius a M=M := r_large ha.1 (le_max_left ..)
  have cont : Continuous (radius a) := by unfold radius; fun_prop
  obtain ⟨r,hr,eqn⟩ := (intermediate_value_Icc (show 0≤M from hz.le.trans (le_max_right ..)) cont.continuousOn)
    (show ‖z‖∈Icc (radius a 0) (radius a M) by rw [rM,r0,mul_zero]; exact ⟨hz.le,le_max_right ..⟩)
  have rp : 0<r := by
    rcases hr.1.eq_or_lt with e|e
    · rw [←e,r0,mul_zero] at eqn; linarith
    · exact e
  let t := r/‖z‖
  have tp : 0<t := div_pos rp hz
  refine ⟨t • z,?_⟩
  have nt : ‖t • z‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,show t*‖z‖=r from div_mul_cancel₀ _ hz.ne']
  rw [act,gain_scale tp,nt,eqn,smul_smul,show ‖z‖/r*t=1 by dsimp [t]; field_simp,one_smul]

private theorem act_closed : IsClosedMap act := by
  intro s hs
  let K := Metric.closedBall (0:ℂ) 3
  let exterior : Set ℂ := {z | 3≤‖z‖}
  have eqn : act '' s=act '' (K∩s) ∪ (exterior∩s) := by
    ext x; constructor
    · rintro ⟨z,hz,rfl⟩; by_cases hk : ‖z‖≤3
      · exact Or.inl ⟨z,⟨by simpa [K,Metric.mem_closedBall,dist_zero_right] using hk,hz⟩,rfl⟩
      · have hf := act_fixed (le_of_not_ge hk); rw [hf]; exact Or.inr ⟨le_of_not_ge hk,hz⟩
    · rintro (⟨z,h,rfl⟩|⟨h,k⟩)
      · exact ⟨z,h.2,rfl⟩
      · exact ⟨x,k,act_fixed h⟩
  rw [eqn]; exact (((isCompact_closedBall ..).inter_right hs).image act_cont).isClosed.union
    ((isClosed_le continuous_const continuous_norm).inter hs)

def flat : ℂ ≃ₜ ℂ := (Equiv.ofBijective act ⟨act_inj,act_surj⟩).toHomeomorphOfContinuousClosed act_cont act_closed
theorem flat_unit_bound {z : ℂ} (hz : ‖z‖≤1) : ‖flat z‖≤2 := by
  change ‖act z‖≤2; rw [act_norm]; linarith [(r_range (gain_mem z) (norm_nonneg z)).2]

theorem flat_fixed {z : ℂ} (hz : 3≤‖z‖) : flat z=z := act_fixed hz

private theorem inner {z : ℂ} (hz : ‖z‖≤1) : flat z=gain z • z := by
  by_cases h : z=0
  · change act z=_; simp [h,act]
  change (radius (gain z) ‖z‖ / ‖z‖) • z=_
  rw [r_small (gain_mem z).1 (norm_nonneg _) hz,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

private theorem gain_box (z : ℂ) : gain z * box z=‖z‖ := by
  by_cases h : z=0
  · simp [h,box]
  · have b := box_pos h
    rw [gain,max_eq_right ((one_le_div b).mpr (box_le z)),div_mul_cancel₀ _ b.ne']

private theorem disk_square (z : ℂ) : box (flat z)≤1 ↔ ‖z‖≤1 := by
  by_cases hz : ‖z‖≤1
  · rw [inner hz,box_scale (zero_le_one.trans (gain_mem _).1),gain_box]
  · refine iff_of_false (fun H => ?_) hz
    have hn : 1<‖z‖ := lt_of_not_ge hz
    have k := (r_mono (gain_mem z)) hn
    rw [r_small (gain_mem z).1 zero_le_one le_rfl,mul_one] at k
    have b := gain_box (flat z); change gain (act z)*_=‖act z‖ at b
    rw [act_gain,act_norm] at b
    have m := mul_le_mul_of_nonneg_left H (zero_le_one.trans (gain_mem z).1)
    linarith

private def wire (w : closedDisk) : ℂ := ⟨w.val.1,w.val.2⟩
private theorem norm_wire (w : closedDisk) : ‖wire w‖≤1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]; change w.val.1*w.val.1+w.val.2*w.val.2≤1^2
  nlinarith only [show w.val.1^2+w.val.2^2≤1 from w.property]
private theorem wire_cont : Continuous wire := by
  exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val

private def encode (a : ℝ) (h : |a|≤1) : unitInterval := ⟨(a+1)/2,by
  obtain ⟨l,r⟩ := abs_le.mp h; constructor <;> linarith⟩
private def forward (w : closedDisk) : unitInterval × unitInterval :=
  let k := (disk_square (wire w)).mpr (norm_wire w)
  (encode _ ((le_max_left ..).trans k),encode _ ((le_max_right ..).trans k))

def parameter : closedDisk ≃ₜ unitInterval × unitInterval := by
  let f := forward
  have continuous_f : Continuous f := by
    have h := flat.continuous.comp wire_cont
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact ((Complex.continuous_re.comp h).add continuous_const).div_const _
    · exact ((Complex.continuous_im.comp h).add continuous_const).div_const _
  have injective_f : Injective f := by
    intro w v e
    have a := congrArg (fun q : unitInterval × unitInterval => q.1.val) e
    have b := congrArg (fun q : unitInterval × unitInterval => q.2.val) e
    change ((flat (wire w)).re+1)/2=((flat (wire v)).re+1)/2 at a
    change ((flat (wire w)).im+1)/2=((flat (wire v)).im+1)/2 at b
    have ez : wire w=wire v := flat.injective (Complex.ext (by linarith only [a]) (by linarith only [b]))
    exact Subtype.ext (Prod.ext (congrArg Complex.re ez) (congrArg Complex.im ez))
  have onto : Surjective f := by
    rintro ⟨u,v⟩
    let z : ℂ := ⟨2*u.val-1,2*v.val-1⟩
    let w := flat.symm z
    have h : ‖w‖≤1 := (disk_square w).mp (by
      change box (flat (flat.symm z))≤1; rw [Homeomorph.apply_symm_apply]
      apply max_le <;> apply abs_le.mpr <;> constructor <;> dsimp [z] <;> linarith [u.property.1,u.property.2,v.property.1,v.property.2])
    have hw : (w.re,w.im)∈closedDisk := by
      have k := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
      rw [Complex.sq_norm,Complex.normSq_apply] at k
      change w.re^2+w.im^2≤1; nlinarith only [k]
    let p : closedDisk := ⟨(w.re,w.im),hw⟩
    have k : flat (wire p)=z := flat.apply_symm_apply _
    refine ⟨p,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change ((flat (wire p)).re+1)/2=u.val; rw [k]; dsimp [z]; ring
    · change ((flat (wire p)).im+1)/2=v.val; rw [k]; dsimp [z]; ring
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨injective_f,onto⟩) continuous_f

theorem flat_pos (w : closedDisk) : flat ⟨w.val.1,w.val.2⟩=
    ⟨2*(parameter w).1.val-1,2*(parameter w).2.val-1⟩ := by
  change flat (wire w)=⟨2*(((flat (wire w)).re+1)/2)-1,2*(((flat (wire w)).im+1)/2)-1⟩
  apply Complex.ext <;> dsimp <;> ring

theorem flat_neg (w : closedDisk) : flat ⟨-w.val.1,w.val.2⟩=
    ⟨-(2*(parameter w).1.val-1),2*(parameter w).2.val-1⟩ := by
  let z := wire w
  let z' : ℂ := ⟨-w.val.1,w.val.2⟩
  have hn : ‖z'‖=‖z‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]; dsimp [z,z',wire]; ring)
  have hg : gain z'=gain z := by simp [gain,box,hn,z',z,wire]
  have H := flat_pos w
  change flat z=_ at H
  rw [inner (norm_wire w)] at H
  change flat z'=_
  rw [inner (hn.trans_le (norm_wire w)),hg]
  apply Complex.ext
  · have e := congrArg Complex.re H
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e ⊢
    change gain z*(-w.val.1)=_
    change gain z*w.val.1=_ at e
    linarith
  · have e := congrArg Complex.im H
    simpa only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,z,z',wire] using e

/-- The disk radius equals the box radius in the rectangular disk coordinates. -/
theorem parameter_radius (w : closedDisk) :
    max |2*(parameter w).1.val-1| |2*(parameter w).2.val-1| = ‖(⟨w.val.1,w.val.2⟩:ℂ)‖ := by
  let z := wire w
  have e : box (flat z)=‖z‖ := by rw [inner (norm_wire w),box_scale (zero_le_one.trans (gain_mem _).1),gain_box]
  rw [show flat z = _ from flat_pos w] at e
  exact e

end EmbeddedSurfaces.Geometry.Seed.FaceSquare
#print axioms EmbeddedSurfaces.Geometry.Seed.FaceSquare.flat
#print axioms EmbeddedSurfaces.Geometry.Seed.FaceSquare.flat_fixed
#print axioms EmbeddedSurfaces.Geometry.Seed.FaceSquare.parameter
#print axioms EmbeddedSurfaces.Geometry.Seed.FaceSquare.flat_pos
#print axioms EmbeddedSurfaces.Geometry.Seed.FaceSquare.flat_neg
