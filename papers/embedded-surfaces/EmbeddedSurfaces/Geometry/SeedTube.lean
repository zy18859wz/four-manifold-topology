import EmbeddedSurfaces.Geometry.SeedFrame
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import EmbeddedSurfaces.Geometry.TubularExterior
import EmbeddedSurfaces.Topology.CompactCollar

/-! A single framed tube for the round seed. The compactness argument selects
a uniform width on which the outward normal map is an embedding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.Tube
open Set Function Filter Topology Manifold
open scoped ContDiff Topology Manifold
variable (g : ℕ)

def translate (u : surface g × ℝ) : Space := u.1.val + u.2 • Frame.outward g u.1.val
private abbrev Model := Euclid 2 × ℝ

/-- In the adapted coordinates the normal derivative is an isomorphism.
The local witness retains smoothness in both directions. -/
theorem translate_local (s : surface g) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Space) ∞ (translate g) (s,0) := by
  let c := adaptedAt g s
  let a := c.chart s s
  let φ := fun u : Euclid 2 => c.e.symm (u,(0:ℝ))
  let ψ := fun x : Space => (c.e x).1
  have hs : s.val ∈ c.e.source := in_adaptedAt g s
  have ht : a ∈ (c.chart s).target := (c.chart s).map_source hs
  have base : φ a = s.val := (c.chart_inverse s ht).symm.trans (congrArg Subtype.val ((c.chart s).left_inv hs))
  have hcφ : ContDiffAt ℝ ∞ φ a :=
    (c.inverse_smooth.contDiffAt (c.e.open_target.mem_nhds ht)).comp a (contDiffAt_id.prodMk contDiffAt_const)
  have hcψ : ContDiffAt ℝ ∞ ψ (φ a) :=
    contDiffAt_fst.comp _ (c.smooth.contDiffAt (base ▸ c.e.open_source.mem_nhds hs))
  let D := fderiv ℝ φ a
  have hd : HasFDerivAt φ D a := (hcφ.differentiableAt (by simp)).hasFDerivAt
  have sec : ψ ∘ φ =ᶠ[𝓝 a] id := by
    filter_upwards [(c.chart s).open_target.mem_nhds ht] with u hu
    exact congrArg Prod.fst (c.e.right_inv hu)
  have lev : level g ∘ φ =ᶠ[𝓝 a] fun _ => (0:ℝ) := by
    filter_upwards [(c.chart s).open_target.mem_nhds ht] with u hu
    exact ((c.last (φ u)).symm.trans (congrArg Prod.snd (c.e.right_inv hu)))
  have ld : Function.Injective D := by
    have h := (((hcψ.differentiableAt (by simp)).hasFDerivAt.comp a hd).congr_of_eventuallyEq sec.symm).unique
      (hasFDerivAt_id a)
    intro x y he
    have hv (x : Euclid 2) := congrArg (fun m : Euclid 2 →L[ℝ] Euclid 2 => m x) h
    exact (hv x).symm.trans ((congrArg (fderiv ℝ ψ (φ a)) he).trans (hv y))
  have zero (x : Euclid 2) : Frame.derivative g s.val (D x) = 0 := by
    have h := ((((level_smooth g).differentiable (by simp) (φ a)).hasFDerivAt.comp a hd).congr_of_eventuallyEq lev.symm).unique (hasFDerivAt_const _ _)
    rw [← base]
    exact congrArg (fun m : Euclid 2 →L[ℝ] ℝ => m x) h
  let W := fun q : Model => φ q.1 + q.2 • Frame.outward g (φ q.1)
  let u : Model := (a,0)
  have hcbase : ContDiffAt ℝ ∞ (fun q : Model => φ q.1) u := by
    exact ContDiffAt.comp (f := (Prod.fst : Model → Euclid 2)) (g := φ) u hcφ contDiffAt_fst
  have hcn : ContDiffAt ℝ ∞ (fun q : Model => Frame.outward g (φ q.1)) u := by
    have hc : ContDiffAt ℝ ∞ (Frame.outward g) (φ u.1) := base.symm ▸ Frame.outward_smooth s
    exact ContDiffAt.comp (g := Frame.outward g) (f := fun q : Model => φ q.1) u hc hcbase
  have hcW : ContDiffAt ℝ ∞ W u := hcbase.add (contDiffAt_snd.smul hcn)
  let N : Model →L[ℝ] Space := D.comp (ContinuousLinearMap.fst ℝ _ _) +
    (ContinuousLinearMap.snd ℝ _ _).smulRight (Frame.outward g s.val)
  have hN : HasFDerivAt W N u := by
    have h := (hd.comp u hasFDerivAt_fst).add
      (hasFDerivAt_snd.smul (hcn.differentiableAt (by simp)).hasFDerivAt)
    simp only [u,zero_smul,zero_add,base] at h
    exact h
  have inj : Injective N := by
    apply (injective_iff_map_eq_zero N).2
    rintro ⟨v,t⟩ he
    change D v + t • Frame.outward g s.val = 0 at he
    have hz := congrArg (Frame.derivative g s.val) he
    simp only [map_add,map_smul,map_zero,zero,Frame.outward_unit,zero_add,smul_eq_mul,mul_one] at hz
    subst t
    simp only [zero_smul,add_zero] at he
    exact Prod.ext (ld (he.trans (map_zero D).symm)) rfl
  have dim : Module.finrank ℝ Model = Module.finrank ℝ Space := by simp [Space,Module.finrank_prod]
  let e := ContinuousLinearEquiv.ofBijective N (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj))
  have hdW : HasStrictFDerivAt W (e : Model →L[ℝ] Space) u := by
    rw [show (e : Model →L[ℝ] Space) = N from ContinuousLinearEquiv.coe_ofBijective N _ _]
    exact hcW.hasStrictFDerivAt hN (by simp)
  let d := hdW.toOpenPartialHomeomorph W
  have smoothNear (q : Model) (h : q.1 ∈ (c.chart s).target) : ContDiffAt ℝ ∞ W q := by
    have phi : ContDiffAt ℝ ∞ (fun w : Model => φ w.1) q := (c.inverse_smooth.contDiffAt (c.e.open_target.mem_nhds h)).comp q
      (contDiffAt_fst.prodMk contDiffAt_const)
    have surfaceValue : (((c.chart s).symm q.1).val) = φ q.1 := c.chart_inverse s h
    have out : ContDiffAt ℝ ∞ (Frame.outward g) (φ q.1) :=
      surfaceValue ▸ Frame.outward_smooth ((c.chart s).symm q.1)
    exact phi.add (contDiffAt_snd.smul (ContDiffAt.comp (f:=fun w : Model => φ w.1) (g:=Frame.outward g) q out phi))
  let U := interior {q : Model | q.1 ∈ (c.chart s).target ∧ (fderiv ℝ W q).IsInvertible}
  have inv : (fderiv ℝ W u).IsInvertible := ⟨e,hdW.hasFDerivAt.fderiv.symm⟩
  have hu : u ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    have hh : ∀ᶠ q : Model in 𝓝 u, q.1 ∈ (c.chart s).target :=
      continuous_fst.continuousAt.eventually ((c.chart s).open_target.mem_nhds ht)
    exact hh.and ((hcW.continuousAt_fderiv (by simp)).eventually inv.eventually_nhds)
  let m := d.restr U
  have src : m.source = d.source ∩ U := by simp [m,U]
  let eu : PartialDiffeomorph 𝓘(ℝ,Model) 𝓘(ℝ,Space) Model Space ∞ :=
    { toPartialEquiv := m.toPartialEquiv
      open_source := m.open_source
      open_target := m.open_target
      contMDiffOn_toFun := by
        intro q hq
        exact (smoothNear q ((interior_subset ((src ▸ hq).2)) : q.1 ∈ (c.chart s).target ∧ _).1).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro y hy
        have hq := m.map_target hy
        rw [src] at hq
        have h := interior_subset hq.2
        have hW := smoothNear (m.symm y) h.1
        obtain ⟨B,hB⟩ := h.2
        have der : HasFDerivAt d (B : Model →L[ℝ] Space) (m.symm y) := by
          rw [hB]; exact (hW.differentiableAt (by simp)).hasFDerivAt
        have hdy : y ∈ d.target := (m.right_inv hy) ▸ d.map_source hq.1
        exact (d.contDiffAt_symm hdy der hW).contMDiffAt.contMDiffWithinAt }
  let chart := (c.chart s).prod (OpenPartialHomeomorph.refl ℝ)
  have atlas : c.chart s ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (surface g) :=
    IsManifold.subset_maximalAtlas (mem_range_self s)
  let sc : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Model) (surface g × ℝ) Model ∞ :=
    { toPartialEquiv := chart.toPartialEquiv
      open_source := chart.open_source
      open_target := chart.open_target
      contMDiffOn_toFun := by
        apply ContMDiffOn.prodMk_space _ contMDiff_snd.contMDiffOn
        exact (contMDiffOn_of_mem_maximalAtlas atlas).comp contMDiff_fst.contMDiffOn (fun _ h => h.1)
      contMDiffOn_invFun := by
        apply ContMDiffOn.prodMk _ contDiff_snd.contMDiff.contMDiffOn
        exact (contMDiffOn_symm_of_mem_maximalAtlas atlas).comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1) }
  refine ⟨sc.trans eu,⟨⟨hs,mem_univ _⟩,(src.symm ▸ ⟨hdW.mem_toOpenPartialHomeomorph_source,hu⟩ : u ∈ m.source)⟩,?_⟩
  intro q hq
  have sq : q.1 ∈ (c.chart s).source := hq.1.1
  have eqn : φ (c.chart s q.1) = q.1.val :=
    (c.chart_inverse s ((c.chart s).map_source sq)).symm.trans (congrArg Subtype.val ((c.chart s).left_inv sq))
  change _ = φ (c.chart s q.1) + q.2 • Frame.outward g (φ (c.chart s q.1))
  rw [eqn]; rfl

private theorem extend_chart (s : surface g) :
    ∃ d : OpenPartialHomeomorph (surface g × ℝ) Space, (s,0) ∈ d.source ∧
      EqOn (translate g) d d.source := by
  obtain ⟨d,hd,he⟩ := translate_local g s
  exact ⟨d.toOpenPartialHomeomorph,hd,he⟩

theorem width_exists : ∃ r : ℝ, 0 < r ∧ IsOpenEmbedding (translate g ∘ CompactCollar.compress (S := surface g) r) := by
  have localChart : IsLocalHomeomorphOn (translate g) (univ ×ˢ ({0} : Set ℝ)) := by
    apply IsLocalHomeomorphOn.mk
    rintro ⟨s,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t; exact extend_chart g s
  have core : Injective (fun s : surface g => translate g (s,0)) := by simpa [translate] using (Subtype.val_injective (p := fun x => x ∈ surface g))
  obtain ⟨r,hr,hi,hl⟩ := CompactCollar.width core localChart
  exact ⟨r,hr,CompactCollar.embedding hr hi hl⟩

private def collar := translate g ∘ CompactCollar.compress (S := surface g) (width_exists g).choose
private theorem collar_open : IsOpenEmbedding (collar g) := (width_exists g).choose_spec.2

/-- Reorder the real and imaginary normal directions for the affine chart. -/
def swap : (surface g × ℂ) ≃ₜ ((surface g × ℝ) × ℝ) where
  toFun q := ((q.1,-q.2.im),q.2.re)
  invFun q := (q.1.1,⟨q.2,-q.1.2⟩)
  left_inv q := by rcases q with ⟨s,⟨x,y⟩⟩; simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_fst.fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_snd.prodMk (continuous_fst.snd.neg)))

def affine (q : surface g × ℂ) : Puncture.Four := (collar g (swap g q).1,(swap g q).2)

theorem affine_open : IsOpenEmbedding (affine g) :=
  ((collar_open g).prodMap (Homeomorph.refl ℝ).isOpenEmbedding).comp (swap g).isOpenEmbedding

@[simp] theorem affine_real (s : surface g) (r : ℝ) : affine g (s,(r:ℂ)) = (s.val,r) := by
  change (s.val + (OpenPartialHomeomorph.univBall (0:ℝ) (width_exists g).choose (-((r:ℂ).im))) • _, (r:ℂ).re) = _
  simp

/-- The open normal strip, with width fixed by compactness. -/
def beta (t : ℝ) := OpenPartialHomeomorph.univBall (0:ℝ) (width_exists g).choose t

theorem beta_formula (t : ℝ) : beta g t = (width_exists g).choose * ((Real.sqrt (1+‖t‖^2))⁻¹*t) := by
  unfold beta OpenPartialHomeomorph.univBall
  rw [dif_pos (width_exists g).choose_spec.1]
  change (width_exists g).choose • ((Real.sqrt (1+‖t‖^2))⁻¹ • t) + (0:ℝ) = _
  simp

theorem beta_zero : beta g 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _

theorem off_core {s : surface g} {t : ℝ} (h : level g (s.val + beta g t • Frame.outward g s.val) = 0) : t = 0 := by
  let y : surface g := ⟨_,h⟩
  have hx : collar g (s,t) = collar g (y,0) := by
    change y.val = y.val + beta g 0 • Frame.outward g y.val
    simp [beta_zero]
  exact congrArg Prod.snd ((collar_open g).injective hx)

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

/-- A framed open normal neighbourhood of the actual round embedded seed,
obtained by shrinking the outward normal strip uniformly over the compact core. -/
def framed : ProductTube (roundMap p L g) where
  chart := ((Rim.puncture p L).symm.isOpenEmbedding (by simp)).comp (affine_open g) |>.toOpenPartialHomeomorph _
  full := rfl
  zero s := congrArg (Rim.puncture p L).symm (affine_real g s 0)

/-- On the positive real ray of the product framing the section is exactly
the fourth-coordinate parallel. -/
theorem framed_real (s : surface g) (r : ℝ) :
    (framed g p L).chart (s,(r:ℂ)) = (Rim.puncture p L).symm (s.val,r) :=
  congrArg (Rim.puncture p L).symm (affine_real g s r)

theorem section_trivial (s : surface g) (x : OAI.AlgebraicTopology.VanKampen.Loops _ s) :
    Boundary.sectionHom (framed g p L).boundary s x = 1 := by
  let u : C(surface g,OpenComplement (roundMap p L g)) :=
    (framed g p L).boundary.comp ((ContinuousMap.id (surface g)).prodMk (ContinuousMap.const (surface g) (1:Circle)))
  let v := (Complement.toRound g p L).comp (Equatorial.push (Complement.function g) (OAI.AlgebraicTopology.VanKampen.into (surface g)) ⟨1,show (0:ℝ)<1 from zero_lt_one⟩)
  have eqn : u = v := ContinuousMap.ext fun q => Subtype.ext (framed_real g p L q 1)
  change RimIncidence.onLoops u s x = 1
  rw [eqn]; exact Complement.parallel g p L _ _ _

end EmbeddedSurfaces.Geometry.Seed.Tube

#print axioms EmbeddedSurfaces.Geometry.Seed.Tube.translate_local
