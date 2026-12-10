import EmbeddedSurfaces.Geometry.SeedProductMarking
import EmbeddedSurfaces.Geometry.SeedFaceSwap

/-! The marked front face of the cube in fixed affine coordinates. Disk
motions on its interior extend through the cube, and vertical rescaling on
the front face extends across its two edges by a radial homeomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
namespace EmbeddedSurfaces.Geometry.Seed.CubeRows
open HeightBall

theorem mem_cube (x y z : ℝ) : ((x,y),z) ∈ Metric.closedBall (0:Plane × ℝ) 1 ↔
    (|x| ≤ 1 ∧ |y| ≤ 1) ∧ |z| ≤ 1 := by
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]

def row (g : ℕ) (v : Cube) : ℂ := ⟨16*radius g*v.val.1.1,16*v.val.2⟩

def box (g : ℕ) : Set ℂ := {z | |z.re| ≤ 16*radius g ∧ |z.im| ≤ 16}

private theorem row_mem (g : ℕ) (v : Cube) : row g v ∈ box g := by
  have hv := (mem_cube ..).mp v.property
  have hR : 0 ≤ 16*radius g := by linarith [radius_pos g]
  constructor
  · change |16*radius g*v.val.1.1| ≤ _
    rw [abs_mul,abs_of_nonneg hR]
    simpa using mul_le_mul_of_nonneg_left hv.1.1 hR
  · change |16*v.val.2| ≤ 16
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤16)]
    linarith [hv.2]

private def split (g : ℕ) : Cube ≃ₜ box g × CutBall.Bank where
  toFun v := (⟨row g v,row_mem g v⟩,⟨v.val.1.2,abs_le.mp ((mem_cube ..).mp v.property).1.2⟩)
  invFun q := ⟨((q.1.val.re/(16*radius g),q.2.val),q.1.val.im/16),by
    rw [mem_cube]
    have hR : 0 < 16*radius g := by linarith [radius_pos g]
    exact ⟨⟨by rw [abs_div,abs_of_pos hR,div_le_iff₀ hR,one_mul]; exact q.1.property.1,
      abs_le.mpr q.2.property⟩,by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<16),div_le_iff₀ (by norm_num : (0:ℝ)<16),one_mul]; exact q.1.property.2⟩⟩
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext (by change (16*radius g*q.val.1.1)/_ = _; field_simp [(radius_pos g).ne']) rfl)
      (by change (16*q.val.2)/16 = _; ring)
  right_inv q := by
    refine Prod.ext ?_ (Subtype.ext rfl)
    apply Subtype.ext
    apply Complex.ext
    · change 16*radius g*(q.1.val.re/(16*radius g)) = _; field_simp [(radius_pos g).ne']
    · change 16*(q.1.val.im/16) = _; ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun v : Cube => (16*radius g*v.val.1.1,16*v.val.2)) by fun_prop)
    · apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

private theorem preserves {g : ℕ} (f : ℂ ≃ₜ ℂ) (hf : ∀ x ∉ box g, f x=x) (x : ℂ) :
    f x ∈ box g ↔ x ∈ box g := by
  constructor
  · intro hx; by_contra hn; exact hn ((hf x hn) ▸ hx)
  · intro hx; by_contra hn; exact hn ((f.injective (hf (f x) hn)).symm ▸ hx)

def lift (g : ℕ) (f : ℂ ≃ₜ ℂ) (hf : ∀ x ∉ box g, f x=x) : Cube ≃ₜ Cube :=
  let b := f.subtype (fun x => (preserves f hf x).symm)
  (split g).trans ((b.prodCongr (Homeomorph.refl _)).trans (split g).symm)

theorem lift_row (g : ℕ) (f : ℂ ≃ₜ ℂ) (hf : ∀ x ∉ box g, f x=x) (v : Cube) :
    row g (lift g f hf v) = f (row g v) := by
  let b := f.subtype (fun x => (preserves f hf x).symm)
  exact congrArg (fun q : box g × CutBall.Bank => q.1.val)
    ((split g).apply_symm_apply ((b.prodCongr (Homeomorph.refl _)) (split g v)))

theorem lift_y (g : ℕ) (f : ℂ ≃ₜ ℂ) (hf : ∀ x ∉ box g, f x=x) (v : Cube) :
    (lift g f hf v).val.1.2 = v.val.1.2 := rfl

private def tilt (k : ℝ) (v : Plane) : Plane := (v.1,k*v.2)
private def unitTilt (k : ℝ) (v : Plane) := (‖v‖/‖tilt k v‖) • tilt k v
private theorem tilt_ne {k : ℝ} (hk : 0<k) {v : Plane} (hv : v ≠ 0) : tilt k v ≠ 0 := by
  intro he
  exact hv (Prod.ext (show v.1=0 from congrArg (fun x : Plane => x.1) he)
    ((mul_eq_zero.mp (show k*v.2=0 from congrArg Prod.snd he)).resolve_left hk.ne'))

private theorem tilt_norm {k : ℝ} (hk : 0<k) (v : Plane) : ‖unitTilt k v‖ = ‖v‖ := by
  rw [unitTilt,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hz : v=0
  · simp [hz]
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (tilt_ne hk hz))]

private theorem tilt_inverse {k : ℝ} (hk : 0<k) (v : Plane) : unitTilt k⁻¹ (unitTilt k v) = v := by
  by_cases hz : v=0
  · simp [hz,unitTilt,tilt]
  let t := ‖v‖/‖tilt k v‖
  have ht : 0<t := div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr (tilt_ne hk hz))
  have he : tilt k⁻¹ (unitTilt k v) = t • v := by
    apply Prod.ext
    · rfl
    · change k⁻¹*(t*(k*v.2)) = t*v.2
      field_simp
  change (‖unitTilt k v‖/‖tilt k⁻¹ (unitTilt k v)‖) • tilt k⁻¹ (unitTilt k v) = v
  rw [tilt_norm hk,he,norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul]
  rw [show ‖v‖/(t*‖v‖)*t=1 by field_simp [ht.ne',norm_ne_zero_iff.mpr hz],one_smul]

private theorem tilt_cont {k : ℝ} (hk : 0<k) : Continuous (unitTilt k) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v=0
  · subst v
    change Tendsto (unitTilt k) (nhds 0) (nhds (unitTilt k 0))
    rw [show unitTilt k 0 = 0 by simp [unitTilt]]
    exact squeeze_zero_norm (fun x => (tilt_norm hk x).le)
      (by simpa only [norm_zero] using continuous_norm.tendsto (0:Plane))
  · have h : Continuous (tilt k) := by unfold tilt; fun_prop
    exact (continuous_norm.continuousAt.div (continuous_norm.comp h).continuousAt
      (norm_ne_zero_iff.mpr (tilt_ne hk hv))).smul h.continuousAt

private def reheightMap {k : ℝ} (hk : 0<k) (v : Cube) : Cube :=
  let a := unitTilt k (v.val.1.2,v.val.2)
  ⟨((v.val.1.1,a.1),a.2),by
    have hv := (mem_cube ..).mp v.property
    have hn : ‖a‖≤1 := (tilt_norm hk _).le.trans (max_le hv.1.2 hv.2)
    exact (mem_cube ..).mpr ⟨⟨hv.1.1,(le_max_left ..).trans hn⟩,(le_max_right ..).trans hn⟩⟩

def reheight (k : ℝ) (hk : 0 < k) : Cube ≃ₜ Cube where
  toFun := reheightMap hk
  invFun := reheightMap (inv_pos.mpr hk)
  left_inv q := Subtype.ext (Prod.ext (Prod.ext rfl (congrArg (fun a : Plane => a.1) (tilt_inverse hk (q.val.1.2,q.val.2))))
    (congrArg (fun a : Plane => a.2) (tilt_inverse hk (q.val.1.2,q.val.2))))
  right_inv q := by
    have h := tilt_inverse (inv_pos.mpr hk) (q.val.1.2,q.val.2)
    rw [inv_inv] at h
    exact Subtype.ext (Prod.ext (Prod.ext rfl (congrArg (fun a : Plane => a.1) h)) (congrArg (fun a : Plane => a.2) h))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc := (tilt_cont hk).comp (show Continuous (fun v : Cube => (v.val.1.2,v.val.2)) by fun_prop)
    exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk hc.fst |>.prodMk hc.snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hc := (tilt_cont (inv_pos.mpr hk)).comp (show Continuous (fun v : Cube => (v.val.1.2,v.val.2)) by fun_prop)
    exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk hc.fst |>.prodMk hc.snd

theorem reheight_front (k : ℝ) (hk : 0 < k) (v : Cube) (hy : v.val.1.2=1)
    (hz : |k*v.val.2| ≤ 1) :
    (reheight k hk v).val = ((v.val.1.1,1),k*v.val.2) := by
  have hval := ((mem_cube ..).mp v.property).2
  change ((_,(unitTilt k (v.val.1.2,v.val.2)).1),(unitTilt k (v.val.1.2,v.val.2)).2) = _
  rw [hy]
  rw [abs_mul] at hz
  simp [unitTilt,tilt,Prod.norm_def,Real.norm_eq_abs,max_eq_left hz,max_eq_left hval,hz]

theorem reheight_norm (k : ℝ) (hk : 0<k) (v : Cube) :
    ‖(reheight k hk v).val‖ = ‖v.val‖ := by
  let a := unitTilt k (v.val.1.2,v.val.2)
  change max (max ‖v.val.1.1‖ ‖a.1‖) ‖a.2‖ = max (max ‖v.val.1.1‖ ‖v.val.1.2‖) ‖v.val.2‖
  rw [max_assoc,max_assoc]
  exact congrArg (max ‖v.val.1.1‖) (tilt_norm hk (v.val.1.2,v.val.2))

end EmbeddedSurfaces.Geometry.Seed.CubeRows
