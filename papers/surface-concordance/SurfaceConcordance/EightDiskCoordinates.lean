import SurfaceConcordance.EightDiskDomain

/-! Explicit bounded coordinates in the disk, with two independent
compressions transverse to the compact band. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Band Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def level : I := ⟨1/4,by constructor <;> norm_num⟩
theorem level_pos : 0 < level.val := by norm_num [level]
theorem level_lt : level.val < 1 := by norm_num [level]

def slot (x y : ℝ) := Complex.equivRealProdCLM.symm (x/4,y/4)
theorem slot_re (x y : ℝ) : (slot x y).re = x/4 := rfl
theorem slot_im (x y : ℝ) : (slot x y).im = y/4 := rfl
theorem slot_inj (x y z w : ℝ) : slot x y = slot z w ↔ x = z ∧ y = w := by
  rw [Complex.ext_iff,slot_re,slot_re,slot_im,slot_im]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
theorem slot_flip (x y : ℝ) : slot (-x) y = -conj (slot x y) := by
  rw [Complex.ext_iff]
  simp [slot_re,slot_im,neg_div]
theorem slot_lt {x y : ℝ} (hx : x ∈ Icc (-2:ℝ) 2) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖slot x y‖ < 1 := by
  have h := Complex.normSq_eq_norm_sq (slot x y)
  rw [Complex.normSq_apply,slot_re,slot_im] at h
  have hh : x*x ≤ 4 := by nlinarith [hx.1,hx.2]
  have hk : y*y ≤ 1 := by nlinarith [hy.1,hy.2]
  nlinarith [norm_nonneg (slot x y)]
theorem slot_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => slot p.1 p.2) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)

def narrow := Scale.small 1 zero_lt_one

theorem bounded (t : ℝ) : narrow t ∈ Icc (-1:ℝ) 1 := by
  have k := Scale.small_mem 1 zero_lt_one t
  rw [mem_ball_zero_iff,Real.norm_eq_abs] at k
  exact abs_le.mp k.le

theorem axial_exists : ∃ u : Scale, u 1 = 1 ∧ ∀ t, u t ∈ Icc (-2:ℝ) 2 := by
  obtain ⟨u,h,hu⟩ := Scale.axial (isOpen_Ioo (a:=(-2:ℝ)) (b:=2))
    (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  exact ⟨u,h,fun t => Ioo_subset_Icc_self (hu t)⟩

def box : Set Chart := univ ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-2:ℝ) 2 ×ˢ Icc (-1:ℝ) 1
theorem box_compact : IsCompact box :=
  isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

def compress (u : Scale) (p : Chart) : Chart := (p.1,narrow p.2.1,u p.2.2.1,narrow p.2.2.2)
theorem compress_in (u : Scale) (hu : ∀ t,u t ∈ Icc (-2:ℝ) 2) (p : Chart) :
    compress u p ∈ box := ⟨mem_univ _,bounded _,hu _,bounded _⟩
theorem compress_inj (u : Scale) : Function.Injective (compress u) := by
  rintro ⟨x,a,b,c⟩ ⟨y,d,e,f⟩ h
  simp only [compress,Prod.mk.injEq,narrow.inj.eq_iff,u.inj.eq_iff] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
theorem compress_deck (u : Scale) (x : Chart) :
    compress u (deck x) = deck (compress u x) := by simp only [compress,deck,narrow.odd,u.odd]

variable {E : Type} [TopologicalSpace E] (j : C(Cylinder,E))

def body (z : Chart) : E × ℂ := (j (z.1,z.2.1),slot z.2.2.1 z.2.2.2)
theorem body_cont : Continuous (body j) :=
  (j.continuous.comp (by fun_prop)).prodMk (slot_smooth.continuous.comp (by fun_prop))
theorem body_lt (z : Chart) (hz : z ∈ box) : ‖(body j z).2‖ < 1 :=
  slot_lt hz.2.2.1 hz.2.2.2

variable [ChartedSpace (Euc 2) E]
abbrev prodModel := (𝓡 2).prod 𝓘(ℝ,ℂ)

def realBody (u : Scale) (z : FourSpace) := body j (compress u (wrap z))

theorem realBody_smooth (et : Patch.Etale (n:=2) (j ∘ angular)) (u : Scale) :
    ContMDiff 𝓘(ℝ,FourSpace) prodModel ∞ (realBody j u) := by
  have hs : ContDiff ℝ ∞ (fun z : FourSpace => (z.1,narrow z.2.1)) :=
    contDiff_fst.prodMk (narrow.smooth.comp (by fun_prop))
  have hv : ContDiff ℝ ∞ (fun z : FourSpace => (u z.2.2.1,narrow z.2.2.2)) :=
    (u.smooth.comp (by fun_prop)).prodMk (narrow.smooth.comp (by fun_prop))
  exact (et.smooth.comp hs.contMDiff).prodMk (slot_smooth.comp hv).contMDiff

theorem realBody_rank (et : Patch.Etale (n:=2) (j ∘ angular)) (u : Scale) (z : FourSpace) :
    Function.Injective (mfderiv 𝓘(ℝ,FourSpace) prodModel (realBody j u) z) := by
  let a : Plane := (z.1,narrow z.2.1)
  obtain ⟨q,sq,q0,_,left⟩ := et.inverse a
  let b := realBody j u z
  let g : E × ℂ → FourSpace := fun w =>
    ((q w.1).1,narrow.back (q w.1).2,u.back (w.2.re*4),narrow.back (w.2.im*4))
  have sg : ContMDiffAt prodModel 𝓘(ℝ,FourSpace) ∞ g b := by
    have cq : ContMDiffAt prodModel 𝓘(ℝ,Plane) ∞ (q ∘ Prod.fst) b :=
      sq.comp b (f:=Prod.fst) contMDiffAt_fst
    have cu : ContDiffAt ℝ ∞ narrow.back (q b.1).2 := by
      change ContDiffAt ℝ ∞ narrow.back (q ((j ∘ angular) a)).2
      rw [q0]; exact (narrow.localInv _).1
    have ct : ContDiffAt ℝ ∞ u.back (b.2.re*4) := by
      change ContDiffAt ℝ ∞ u.back ((u z.2.2.1/4)*4)
      rw [div_mul_cancel₀ _ (by norm_num)]
      exact (u.localInv _).1
    have cv : ContDiffAt ℝ ∞ narrow.back (b.2.im*4) := by
      change ContDiffAt ℝ ∞ narrow.back ((narrow z.2.2.2/4)*4)
      rw [div_mul_cancel₀ _ (by norm_num)]
      exact (narrow.localInv _).1
    have re : ContDiff ℝ ∞ (fun w : ℂ => w.re*4) := Complex.reCLM.contDiff.mul contDiff_const
    have im : ContDiff ℝ ∞ (fun w : ℂ => w.im*4) := Complex.imCLM.contDiff.mul contDiff_const
    have p := (contMDiffAt_prod_module_iff _).mp cq
    exact (contMDiffAt_prod_module_iff _).mpr ⟨p.1,
      (contMDiffAt_prod_module_iff _).mpr ⟨cu.contMDiffAt.comp b (f:=Prod.snd ∘ q ∘ Prod.fst) p.2,
      (contMDiffAt_prod_module_iff _).mpr ⟨ct.contMDiffAt.comp b (f:=fun w => w.2.re*4)
          (re.contMDiff.comp contMDiff_snd).contMDiffAt,
        cv.contMDiffAt.comp b (f:=fun w => w.2.im*4)
          (im.contMDiff.comp contMDiff_snd).contMDiffAt⟩⟩⟩
  have iv : g ∘ realBody j u =ᶠ[𝓝 z] id := by
    have ct : Continuous (fun w : FourSpace => (w.1,narrow w.2.1)) :=
      continuous_fst.prodMk (narrow.smooth.continuous.comp (by fun_prop))
    filter_upwards [ct.continuousAt.eventually left] with w hw
    have e : q (j (w.1,narrow w.2.1)) = (w.1,narrow w.2.1) := hw
    simp [g,realBody,body,compress,wrap,e,slot_re,slot_im,Scale.inv]
  have df := mfderiv_comp z (sg.mdifferentiableAt (by simp))
    ((realBody_smooth j et u).mdifferentiable (by simp) z)
  rw [iv.mfderiv_eq (I:=𝓘(ℝ,FourSpace)) (I':=𝓘(ℝ,FourSpace)),mfderiv_id] at df
  intro v w h
  have p := congrArg (mfderiv prodModel 𝓘(ℝ,FourSpace) g b) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← df] at p
  exact p

end SurfaceConcordance.DiskBundle
