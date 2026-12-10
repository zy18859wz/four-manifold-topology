import EmbeddedSurfaces.Geometry.SeedSmoothLevelFrame
import EmbeddedSurfaces.Geometry.SmoothTubeShrink
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Normal coordinates along a compact regular curve. Translation in its
smooth normal two-frame and the map reading the two defining functions both
have nonsingular derivatives along the entire zero section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel
private abbrev RI := 𝓘(ℝ,ℝ)
private abbrev Model := ℝ × ℂ
private abbrev CM := RI.prod 𝓘(ℝ,ℂ)
private abbrev J := Complex.equivRealProdCLM
variable {g : ℕ} (D : Data g)

/-- Uncompressed translation in the two marked normal directions. -/
def normalMap (q : D.Curve × ℂ) : Space := q.1.val + frame D q.1.val (J q.2)
/-- Read the original pair of scalar heights in normal coordinates. -/
def heights (q : D.Curve × ℂ) : D.Curve × ℂ := (q.1,J.symm (D.pair (normalMap D q)))

private theorem euclidean {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {u : E} {V : Set E} (o : IsOpen V)
    (hu : u ∈ V) (hf : ContDiffOn ℝ ∞ f V) {L : E →L[ℝ] F} (hL : HasFDerivAt f L u)
    (hI : Bijective L) : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f u := by
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hI.1) (LinearMap.range_eq_top.mpr hI.2)
  have hs : HasStrictFDerivAt f (e : E →L[ℝ] F) u := by
    rw [show (e : E →L[ℝ] F)=L from ContinuousLinearEquiv.coe_ofBijective L _ _]
    exact (hf.contDiffAt (o.mem_nhds hu)).hasStrictFDerivAt hL (by simp)
  let d := hs.toOpenPartialHomeomorph f
  let U := interior {q : E | q∈V ∧ (fderiv ℝ f q).IsInvertible}
  have hi : (fderiv ℝ f u).IsInvertible := ⟨e,hs.hasFDerivAt.fderiv.symm⟩
  have hu' : u∈U := mem_interior_iff_mem_nhds.mpr ((show ∀ᶠ x in 𝓝 u, x∈V from o.mem_nhds hu).and
    (((hf.contDiffAt (o.mem_nhds hu)).continuousAt_fderiv (by simp)).eventually hi.eventually_nhds))
  let m := d.restr U
  have src : m.source=d.source ∩ U := by simp [m,U]
  let c : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ := {
    toPartialEquiv := m.toPartialEquiv
    open_source := m.open_source
    open_target := m.open_target
    contMDiffOn_toFun := hf.contMDiffOn.mono (fun x hx => (interior_subset ((src ▸ hx).2) : x∈V ∧ _).1)
    contMDiffOn_invFun := by
      intro y hy
      have hm := m.map_target hy
      rw [src] at hm
      have h := interior_subset hm.2
      obtain ⟨A,hA⟩ := h.2
      have hc := hf.contDiffAt (o.mem_nhds h.1)
      have der : HasFDerivAt d (A : E →L[ℝ] F) (m.symm y) := by
        rw [hA]; exact (hc.differentiableAt (by simp)).hasFDerivAt
      have hy' : y∈d.target := (m.right_inv hy) ▸ d.map_source hm.1
      exact (d.contDiffAt_symm hy' der hc).contMDiffAt.contMDiffWithinAt }
  exact ⟨c,src.symm ▸ ⟨hs.mem_toOpenPartialHomeomorph_source,hu'⟩,eqOn_refl _ _⟩

private def productChart (s : D.Curve) : PartialDiffeomorph CM 𝓘(ℝ,Model) (D.Curve × ℂ) Model ∞ := by
  let c := adaptedAt D s
  let d := (c.chart s).prod (OpenPartialHomeomorph.refl ℂ)
  have atlas : c.chart s ∈ IsManifold.maximalAtlas RI ∞ D.Curve := IsManifold.subset_maximalAtlas (mem_range_self s)
  exact {
    toPartialEquiv := d.toPartialEquiv
    open_source := d.open_source
    open_target := d.open_target
    contMDiffOn_toFun := (ContMDiffOn.prodMk_space ((contMDiffOn_of_mem_maximalAtlas atlas).comp
      contMDiff_fst.contMDiffOn (fun _ h => h.1)) contMDiff_snd.contMDiffOn)
    contMDiffOn_invFun := (ContMDiffOn.prodMk ((contMDiffOn_symm_of_mem_maximalAtlas atlas).comp
      contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)) contDiff_snd.contMDiff.contMDiffOn) }

theorem local_coordinates (s : D.Curve) :
    IsLocalDiffeomorphAt CM 𝓘(ℝ,Space) ∞ (normalMap D) (s,0) ∧
    IsLocalDiffeomorphAt CM CM ∞ (heights D) (s,0) := by
  let c := adaptedAt D s
  let a := c.chart s s
  let u : Model := (a,0)
  let φ := fun x : ℝ => c.e.symm (x,(0:Plane))
  let ψ := fun x : Space => (c.e x).1
  have hs : s.val∈c.e.source := in_adaptedAt D s
  have ht : a∈(c.chart s).target := (c.chart s).map_source hs
  have base : φ a=s.val := (c.chart_inverse s ht).symm.trans (congrArg Subtype.val ((c.chart s).left_inv hs))
  have phi {b : ℝ} (h : b ∈ (c.chart s).target) : ContDiffAt ℝ ∞ φ b :=
    (c.inverse_smooth.contDiffAt (c.e.open_target.mem_nhds h)).comp b (contDiffAt_id.prodMk contDiffAt_const)
  let E := fderiv ℝ φ a
  have hd : HasFDerivAt φ E a := ((phi ht).differentiableAt (by simp)).hasFDerivAt
  have hcψ : ContDiffAt ℝ ∞ ψ (φ a) := contDiffAt_fst.comp _ (c.smooth.contDiffAt (base ▸ c.e.open_source.mem_nhds hs))
  have sec : ψ ∘ φ =ᶠ[𝓝 a] id := by
    filter_upwards [(c.chart s).open_target.mem_nhds ht] with t h
    exact congrArg Prod.fst (c.e.right_inv h)
  have lev : D.pair ∘ φ =ᶠ[𝓝 a] fun _ => (0:Plane) := by
    filter_upwards [(c.chart s).open_target.mem_nhds ht] with t h
    exact (c.last (φ t)).symm.trans (congrArg Prod.snd (c.e.right_inv h))
  have injE : Injective E := by
    have h := (((hcψ.differentiableAt (by simp)).hasFDerivAt.comp a hd).congr_of_eventuallyEq sec.symm).unique (hasFDerivAt_id a)
    intro x y eq
    have hv (x : ℝ) := congrArg (fun m : ℝ →L[ℝ] ℝ => m x) h
    exact (hv x).symm.trans ((congrArg (fderiv ℝ ψ (φ a)) eq).trans (hv y))
  let L := fderiv ℝ D.pair s.val
  have zero (v : ℝ) : L (E v)=0 := by
    have h := (((D.smooth_pair.differentiable (by simp) (φ a)).hasFDerivAt.comp a hd).congr_of_eventuallyEq lev.symm).unique (hasFDerivAt_const _ _)
    change fderiv ℝ D.pair s.val (E v)=0
    rw [←base]
    exact congrArg (fun m : ℝ →L[ℝ] Plane => m v) h
  let W := fun q : Model => φ q.1 + frame D (φ q.1) (J q.2)
  let V := (Prod.fst : Model→ℝ) ⁻¹' (c.chart s).target
  have ho : IsOpen V := (c.chart s).open_target.preimage continuous_fst
  have smoothW : ContDiffOn ℝ ∞ W V := by
    intro q hq
    have hp := (phi hq).comp q (contDiffAt_fst (F:=ℂ))
    exact (hp.add (((frame_smooth D).contDiffAt.comp q hp).clm_apply (J.contDiff.contDiffAt.comp q contDiffAt_snd))).contDiffWithinAt
  let N : Model →L[ℝ] Space := E.comp (ContinuousLinearMap.fst ℝ _ _) +
    (frame D s.val).comp (J.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))
  have hN : HasFDerivAt W N u := by
    have h := (hd.comp u hasFDerivAt_fst).add ((((frame_smooth D).differentiable (by simp) (φ a)).hasFDerivAt.comp u
      (hd.comp u hasFDerivAt_fst)).clm_apply (J.hasFDerivAt.comp u hasFDerivAt_snd))
    convert! h using 1
    simp only [N,u,Function.comp_apply,base,map_zero,add_zero]
  have jet (v : Model) : L (N v) = J v.2 := by
    change L (E v.1 + (frame D s.val) (J v.2))=_
    rw [map_add,zero,zero_add]
    exact congrArg (fun m : Plane →L[ℝ] Plane => m (J v.2)) (frame_right D s)
  have injN : Injective N := by
    apply (injective_iff_map_eq_zero N).2
    rintro ⟨v,w⟩ h
    have hw : J w=0 := (jet (v,w)).symm.trans ((congrArg L h).trans (map_zero L))
    obtain rfl : w=0 := J.injective (hw.trans (map_zero J).symm)
    change E v + (frame D s.val) (J 0)=0 at h
    simp only [map_zero,add_zero] at h
    exact Prod.ext (injE (h.trans (map_zero E).symm)) rfl
  have dim : Module.finrank ℝ Model=Module.finrank ℝ Space := by simp [Model,Space,Module.finrank_prod]
  have hW := euclidean ho (show u∈V from ht) smoothW hN ⟨injN,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp injN⟩
  let P := productChart D s
  have ps : (s,0)∈P.source := ⟨hs,mem_univ _⟩
  obtain ⟨T,htT,hT⟩ := hW
  have compat (q : D.Curve × ℂ) (hq : q∈P.source) : normalMap D q = W (P q) := by
    have sq : q.1∈(c.chart s).source := hq.1
    have equal : φ (c.chart s q.1) = q.1.val := (c.chart_inverse s ((c.chart s).map_source sq)).symm.trans (congrArg Subtype.val ((c.chart s).left_inv sq))
    change q.1.val + frame D q.1.val (J q.2)=φ (c.chart s q.1)+frame D (φ (c.chart s q.1)) (J q.2)
    rw [equal]
  constructor
  · exact ⟨P.trans T,⟨ps,htT⟩,fun q hq => (compat q hq.1).trans (hT hq.2)⟩
  · let H := fun q : Model => (q.1,J.symm (D.pair (W q)))
    have eq0 : W u=s.val := by change φ a + frame D (φ a) (J 0)=_; rw [map_zero,map_zero,add_zero,base]
    have hg : HasFDerivAt H (ContinuousLinearMap.id ℝ Model) u := by
      have a' := hasFDerivAt_fst (𝕜:=ℝ) (p:=u) |>.prodMk
        (J.symm.hasFDerivAt.comp u (((D.smooth_pair.differentiable (by simp) (W u)).hasFDerivAt).comp u hN))
      convert! a' using 1
      apply ContinuousLinearMap.ext
      intro v
      change v=(v.1,J.symm ((fderiv ℝ D.pair (W u)) (N v)))
      rw [eq0,jet,J.symm_apply_apply]
    have hH := euclidean ho (show u∈V from ht)
      (contDiff_fst.contDiffOn.prodMk (J.symm.contDiff.comp_contDiffOn (D.smooth_pair.comp_contDiffOn smoothW))) hg (bijective_id)
    obtain ⟨B,hB,eB⟩ := hH
    have hPu : B u ∈ P.target := by
      rw [←eB hB]
      exact ⟨ht,mem_univ _⟩
    refine ⟨(P.trans B).trans P.symm,⟨⟨ps,hB⟩,hPu⟩,?_⟩
    intro q hq
    have q0 := hq.1.1
    have eqn : B (P q) = H (P q) := (eB hq.1.2).symm
    change (q.1,J.symm (D.pair (normalMap D q)))=P.symm (B (P q))
    rw [eqn,compat q q0]
    apply Prod.ext
    · exact ((c.chart s).left_inv q0.1).symm
    · rfl

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.local_coordinates
