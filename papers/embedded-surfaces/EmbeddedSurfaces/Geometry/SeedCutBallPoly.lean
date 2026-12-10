import EmbeddedSurfaces.Geometry.SeedCutBallFlat

/-! Transport the actual polynomial solid to a field of polygonal sections.
The reparametrization is computed on every point of each marked disk. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
private instance (g : ℕ) : CompactSpace (Flat g) := (floorFlat g).compactSpace

private def raw (g : ℕ) : C(Flat g,ℝ) :=
  (verticalHeight g).comp (⟨(floorFlat g).symm,(floorFlat g).symm.continuous⟩ : C(Flat g,floor g))
private def divisor (g : ℕ) (q : Flat g) := max (16 * scaleAt g q.val.1) (raw g q)
private theorem divisor_pos {g : ℕ} (q : Flat g) : 0<divisor g q :=
  (mul_pos (by norm_num : (0:ℝ)<16) (scaleAt_pos g q.val.1)).trans_le (le_max_left ..)
@[local fun_prop] private theorem divisor_cont (g : ℕ) : Continuous (divisor g) := by
  unfold divisor; have s := scaleAt_cont g; fun_prop

private def physical (g : ℕ) : C(Flat g,ℝ) :=
  ⟨fun q => raw g q/divisor g q,by
    apply Continuous.div (raw g).continuous _ (fun q => (divisor_pos q).ne')
    unfold divisor; have hs := scaleAt_cont g; fun_prop⟩
private theorem physical_mem {g : ℕ} (q : Flat g) : physical g q ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Real.sqrt_nonneg _) (divisor_pos q).le,(div_le_one (divisor_pos q)).2 (le_max_right ..)⟩

private def initial (g : ℕ) : model g ≃ₜ thickening (raw g) :=
  (verticalEquiv g).trans (HeightBall.changeBase (floorFlat g) (verticalHeight g))

private def scaleZ (g : ℕ) : thickening (raw g) ≃ₜ thickening (physical g) where
  toFun p := ⟨(p.val.1,p.val.2/divisor g p.val.1),by
    change |p.val.2/divisor g p.val.1|≤raw g p.val.1/divisor g p.val.1
    rw [abs_div,abs_of_pos (divisor_pos _)]; exact div_le_div_of_nonneg_right p.property (divisor_pos _).le⟩
  invFun q := ⟨(q.val.1,q.val.2*divisor g q.val.1),by
    change |q.val.2*divisor g q.val.1|≤raw g q.val.1
    rw [abs_mul,abs_of_pos (divisor_pos _)]; exact (le_div_iff₀ (divisor_pos _)).mp q.property⟩
  left_inv p := Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ (divisor_pos _).ne'))
  right_inv p := Subtype.ext (Prod.ext rfl (mul_div_cancel_right₀ _ (divisor_pos _).ne'))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (by fun_prop)
    exact Continuous.div (by fun_prop) ((divisor_cont g).comp (continuous_fst.comp continuous_subtype_val)) (fun p => (divisor_pos p.val.1).ne')
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def upperEnd {g : ℕ} (x : Axis g) : Flat g :=
  ⟨(x,taper g x),abs_of_nonneg (taper_nonneg x) |>.le⟩
def lowerEnd {g : ℕ} (x : Axis g) : Flat g :=
  ⟨(x,-taper g x),by change |-taper g x|≤taper g x; rw [abs_neg,abs_of_nonneg (taper_nonneg x)]⟩
def upperCoeff (g : ℕ) : C(Axis g,ℝ) :=
  (physical g).comp ⟨upperEnd,by apply Continuous.subtype_mk; unfold taper; fun_prop⟩
def lowerCoeff (g : ℕ) : C(Axis g,ℝ) :=
  (physical g).comp ⟨lowerEnd,by apply Continuous.subtype_mk; unfold taper; fun_prop⟩
theorem upperCoeff_mem (g : ℕ) (x : Axis g) : upperCoeff g x ∈ Icc (0:ℝ) 1 := physical_mem _
theorem lowerCoeff_mem (g : ℕ) (x : Axis g) : lowerCoeff g x ∈ Icc (0:ℝ) 1 := physical_mem _

private def polygon (g : ℕ) : C(Flat g,ℝ) :=
  ⟨fun p => taper g p.val.1 - |p.val.2| + max 0 p.val.2 * upperCoeff g p.val.1 +
      max 0 (-p.val.2) * lowerCoeff g p.val.1,by unfold taper; fun_prop⟩

private theorem polygon_nonneg {g : ℕ} (q : Flat g) : 0≤polygon g q :=
  add_nonneg (add_nonneg (sub_nonneg.mpr q.property)
    (mul_nonneg (le_max_left ..) (upperCoeff_mem g _).1)) (mul_nonneg (le_max_left ..) (lowerCoeff_mem g _).1)

private theorem tip_raw {g : ℕ} (q : Flat g) (hq : taper g q.val.1=0) : raw g q=0 := by
  let p := (floorFlat g).symm q
  have xeq : (openEquiv g ((capEquiv g) p)).val.1=q.val.1.val :=
    (flatten_x _).symm.trans (congrArg (fun t : Flat g => t.val.1.val) ((floorFlat g).apply_symm_apply q))
  have hr : |q.val.1.val|=radius g := by
    have k := abs_le.mpr q.val.1.property
    unfold taper at hq
    rcases (min_eq_iff).mp hq with h|h <;> linarith [h.1,h.2]
  have hh : 0=verticalHeight g p := by
    rcases p with ⟨⟨⟨⟨x,y⟩,hxy⟩,u⟩,vc⟩
    let z := flattened g x y
    change allShift x z u=q.val.1.val at xeq
    have hX : |allShift x z u|=radius g := xeq ▸ hr
    obtain ⟨_,hz,v⟩ := (capped_mem g x y u).mpr ⟨hxy,vc⟩
    have h2 : z≤2 := (le_abs_self z).trans (hz.trans (min_le_left ..))
    have nn (i : Fin g) : ¬near x i := fun h => hX.not_lt
      (near_bound ((allShift_near h2 (fun j => (v j).2) i).mpr h))
    rw [allShift_none nn] at hX
    have eqn := congrArg (fun a : ℝ => a^2) hX
    rw [sq_abs] at eqn
    have ho := hxy.1; change 0≤(radius g)^2-x^2-y^2 at ho
    have hO : outer g (x,y)=0 := by change (radius g)^2-x^2-y^2=0; linarith [sq_nonneg y]
    change 0=Real.sqrt (profile g (x,y)); simp [profile,hO]
  exact hh.symm

private theorem top_value {g : ℕ} (x : Axis g) : polygon g (upperEnd x)=taper g x*upperCoeff g x := by
  change taper g x - |taper g x| + max 0 (taper g x)*upperCoeff g x+
    max 0 (-taper g x)*lowerCoeff g x=_
  simp [abs_of_nonneg (taper_nonneg x),max_eq_right (taper_nonneg x),max_eq_left (neg_nonpos.mpr (taper_nonneg x))]
private theorem lower_value {g : ℕ} (x : Axis g) : polygon g (lowerEnd x)=taper g x*lowerCoeff g x := by
  change taper g x - |-taper g x| + max 0 (-taper g x)*upperCoeff g x+
    max 0 (- -taper g x)*lowerCoeff g x=_
  simp [abs_of_nonneg (taper_nonneg x),max_eq_right (taper_nonneg x),max_eq_left (neg_nonpos.mpr (taper_nonneg x))]

private theorem zero_iff {g : ℕ} (q : Flat g) : physical g q=0 ↔ polygon g q=0 := by
  rcases (show |q.val.2|≤taper g q.val.1 from q.property).lt_or_eq with h|h
  · have a : 0<physical g q := div_pos (flat_positive q h) (divisor_pos q)
    have b : 0<polygon g q :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg (le_max_left ..) (upperCoeff_mem g _).1)) (mul_nonneg (le_max_left ..) (lowerCoeff_mem g _).1)
    exact iff_of_false a.ne' b.ne'
  by_cases t : taper g q.val.1=0
  · have ey : q.val.2=0 := abs_eq_zero.mp (h.trans t)
    change raw g q/divisor g q=0 ↔ _; rw [tip_raw q t,zero_div]
    change (0:ℝ)=0 ↔ taper g q.val.1 - |q.val.2| + max 0 q.val.2 * upperCoeff g q.val.1 +
      max 0 (-q.val.2) * lowerCoeff g q.val.1 = 0
    simp [t,ey]
  rcases (abs_eq (taper_nonneg q.val.1)).mp h with h|h
  · have e : q=upperEnd q.val.1 := Subtype.ext (Prod.ext rfl h)
    have k := top_value q.val.1; rw [←e] at k
    rw [k,mul_eq_zero,or_iff_right t]
    exact congrArg (fun z => physical g z = 0) e |>.to_iff
  · have e : q=lowerEnd q.val.1 := Subtype.ext (Prod.ext rfl h)
    have k := lower_value q.val.1; rw [←e] at k
    rw [k,mul_eq_zero,or_iff_right t]
    exact congrArg (fun z => physical g z = 0) e |>.to_iff

private def reassoc (g : ℕ) : thickening (polygon g) ≃ₜ polyBody g (upperCoeff g) (lowerCoeff g) where
  toFun q := ⟨(q.val.1.val.1,q.val.1.val.2,q.val.2),q.val.1.property,q.property⟩
  invFun p := ⟨(⟨(p.val.1,p.val.2.1),p.property.1⟩,p.val.2.2),p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.prodMk _ (by fun_prop)
    apply Continuous.subtype_mk; fun_prop

def modelPoly (g : ℕ) : model g ≃ₜ polyBody g (upperCoeff g) (lowerCoeff g) :=
  (((initial g).trans (scaleZ g)).trans
    (HeightBall.changeHeight (physical g) (polygon g) (fun x => (physical_mem x).1) polygon_nonneg zero_iff)).trans (reassoc g)

theorem modelPoly_face {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    let p := modelPoly g (face i b w)
    (p.val.1.val,p.val.2)=(bankX i b w.val.1,1,w.val.2/16) := by
  let f := planarPoint (face i b w)
  let q := floorFlat g f
  let x := q.val.1
  have ⟨ex,ey⟩ := flat_bank i b w
  change x.val=bankX i b w.val.1 at ex
  change q.val.2=1 at ey
  have hd : taper g x=1 := le_antisymm (min_le_left ..)
    (by have h := q.property; change |q.val.2|≤taper g x at h; simpa [ey] using h)
  have e : q=upperEnd x := Subtype.ext (Prod.ext rfl (ey.trans hd.symm))
  have hp : physical g q=polygon g q := by
    have k := top_value x; rw [←e,hd,one_mul] at k
    exact (congrArg (physical g) e).trans k.symm
  let v := scaleZ g (initial g (face i b w))
  have mapped := HeightBall.changeHeight_same (physical g) (polygon g) (fun q => (physical_mem q).1) polygon_nonneg zero_iff v hp
  let C := VerticalDisk.width i * Real.sqrt (VerticalDisk.factor i w.val.1)
  have hC : 0<C := mul_pos (VerticalDisk.width_pos i) (Real.sqrt_pos.mpr (VerticalDisk.factor_pos i _ (VerticalDisk.parameter_bound w.property)))
  have hw := w.property; change w.val.1^2+w.val.2^2≤1 at hw
  have hu : |w.val.1|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith [sq_nonneg w.val.2])
  have rawC : raw g q≤C := by
    change verticalHeight g ((floorFlat g).symm (floorFlat g f))≤C
    rw [Homeomorph.symm_apply_apply]
    change Real.sqrt (profile g (center i,VerticalDisk.ordinate i w.val.1))≤C
    apply Real.sqrt_le_iff.mpr ⟨hC.le,?_⟩
    rw [VerticalDisk.profile_ordinate]
    dsimp [C]; rw [mul_pow,Real.sq_sqrt (VerticalDisk.factor_pos i _ (VerticalDisk.parameter_bound w.property)).le]
    nlinarith only [mul_nonneg
      (mul_nonneg (sq_nonneg (VerticalDisk.width i)) (sq_nonneg w.val.1))
      (VerticalDisk.factor_pos i _ (VerticalDisk.parameter_bound w.property)).le]
  have dd : divisor g q=16*C := by
    change max (16*scaleAt g x.val) (raw g q)=16*C
    rw [ex,scale_bank i b hu]; apply max_eq_left; linarith only [hC,rawC]
  have vz : v.val.2=w.val.2/16 := by
    change C*w.val.2/divisor g q=w.val.2/16
    rw [dd]; field_simp [hC.ne']
  have k := congrArg (fun z : Flat g × ℝ => (z.1.val.1.val,z.1.val.2,z.2)) mapped
  apply k.trans
  change (x.val,q.val.2,v.val.2)=(bankX i b w.val.1,1,w.val.2/16)
  rw [ex,ey,vz]

/-- A strict point of the original solid off the complete system of disks
lies strictly within each bounding polygonal inequality. -/
theorem modelPoly_strict {g : ℕ} (p : model g) (hs : level g (collapse g p).val<0)
    (hn : ∀ i : Fin g, (collapse g p).val ∉ Set.range (VerticalDisk.diskMap i)) :
    let v := modelPoly g p
    |v.val.1.val|<radius g ∧ |v.val.2.1|<taper g v.val.1 ∧
    |v.val.2.2| < taper g v.val.1 - |v.val.2.1| + max 0 v.val.2.1 * upperCoeff g v.val.1 +
      max 0 (-v.val.2.1) * lowerCoeff g v.val.1 := by
  let q := planarPoint p
  let old := (collapse g p).val
  change old.2.2^2-profile g (xy old)<0 at hs
  have hp : 0<profile g q.val.1.val := by
    change 0<profile g (xy old); linarith [sq_nonneg old.2.2]
  have off (i : Fin g) : q.val.1.val.1≠center i ∨ q.val.1.val.2<1 := by
    by_cases h : q.val.1.val.1=center i
    · right; by_contra! hy
      exact hn i (VerticalDisk.range_eq_slice i ▸ ⟨(collapse g p).property,h,hy⟩)
    exact Or.inl h
  let o := openEquiv g (capEquiv g q)
  have ⟨hx,lo,hi⟩ := old_open_strict q hp off
  let base := floorFlat g q
  have xb : |base.val.1.val|<radius g := by
    change |(flattenFloor g o).val.1.val|<_; rw [flatten_x]; exact hx
  have yb : |base.val.2|<taper g base.val.1 := flatten_strict o lo hi
  have zz : |old.2.2|<raw g base := by
    change |old.2.2|<verticalHeight g ((floorFlat g).symm (floorFlat g q))
    rw [Homeomorph.symm_apply_apply]; change |old.2.2|<Real.sqrt (profile g (xy old))
    apply (Real.lt_sqrt (abs_nonneg _)).mpr; rw [sq_abs]; linarith
  let w := scaleZ g (initial g p)
  have hW : |w.val.2|<physical g w.val.1 := by
    change |old.2.2/divisor g base|<raw g base/divisor g base
    rw [abs_div,abs_of_pos (divisor_pos base)]; exact div_lt_div_of_pos_right zz (divisor_pos base)
  let u := HeightBall.changeHeight (physical g) (polygon g) (fun q => (physical_mem q).1) polygon_nonneg zero_iff w
  have ⟨eu,zu⟩ := HeightBall.changeHeight_strict (physical g) (polygon g) (fun q => (physical_mem q).1)
    polygon_nonneg zero_iff w hW
  change u.val.1=base at eu
  change |u.val.1.val.1.val|<radius g ∧ |u.val.1.val.2|<taper g u.val.1.val.1 ∧ |u.val.2|<polygon g u.val.1
  rw [eu]; exact ⟨xb,yb,zu⟩

theorem modelPoly_reflect_height {g : ℕ} (p : model g)
    (h : let v := modelPoly g p; |v.val.2.2| < taper g v.val.1 - |v.val.2.1| +
      max 0 v.val.2.1 * upperCoeff g v.val.1 + max 0 (-v.val.2.1) * lowerCoeff g v.val.1) :
    level g (collapse g p).val<0 := by
  let q := planarPoint p
  let old := (collapse g p).val
  let base := floorFlat g q
  let w := scaleZ g (initial g p)
  let u := HeightBall.changeHeight (physical g) (polygon g) (fun x => (physical_mem x).1) polygon_nonneg zero_iff w
  change |u.val.2| < polygon g u.val.1 at h
  have hW := HeightBall.changeHeight_reflect_strict (physical g) (polygon g) (fun x => (physical_mem x).1)
    polygon_nonneg zero_iff w h
  change |old.2.2/divisor g base| < raw g base/divisor g base at hW
  rw [abs_div,abs_of_pos (divisor_pos base),div_lt_div_iff_of_pos_right (divisor_pos base)] at hW
  change |old.2.2| < verticalHeight g ((floorFlat g).symm (floorFlat g q)) at hW
  rw [Homeomorph.symm_apply_apply] at hW
  change |old.2.2|<Real.sqrt (profile g (xy old)) at hW
  have hs := (Real.lt_sqrt (abs_nonneg _)).mp hW
  rw [sq_abs] at hs
  exact sub_neg.mpr hs

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.modelPoly
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.modelPoly_face
