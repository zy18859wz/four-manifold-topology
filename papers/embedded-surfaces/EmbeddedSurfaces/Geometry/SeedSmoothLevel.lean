import EmbeddedSurfaces.Geometry.SeedRegular
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Regular zero sets on the polynomial surface by small affine perturbation.
The exceptional gradients and constants are parametrized by the two smooth
open sheets and the seam plane, with one additional real multiplier. -/
noncomputable section
open Set Function Topology Filter
open scoped ContDiff ENNReal
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel

abbrev Parameter := (Space →L[ℝ] ℝ) × ℝ
def perturb (f : Space → ℝ) (a : Parameter) (p : Space) := f p + a.1 p - a.2

/-- At every common zero the two defining differentials are independent. -/
def Regular (g : ℕ) (f : Space → ℝ) : Prop :=
  ∀ p ∈ surface g, f p=0 → ∀ t : ℝ, fderiv ℝ f p ≠ t • fderiv ℝ (level g) p

theorem perturb_smooth {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a : Parameter) :
    ContDiff ℝ ∞ (perturb f a) := (hf.add a.1.contDiff).sub contDiff_const

private def exceptional (g : ℕ) (f : Space → ℝ) (q : Space × ℝ) : Parameter :=
  let L := q.2 • fderiv ℝ (level g) q.1 - fderiv ℝ f q.1
  (L, f q.1 + L q.1)

private theorem exceptional_smooth (g : ℕ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (exceptional g f) := by
  let L : Space × ℝ → Space →L[ℝ] ℝ := fun q => q.2 • fderiv ℝ (level g) q.1 - fderiv ℝ f q.1
  have hl : ContDiff ℝ ∞ L := (contDiff_snd.smul (((level_smooth g).fderiv_right (m:=∞) (by simp)).comp contDiff_fst)).sub
    ((hf.fderiv_right (m:=∞) (by simp)).comp contDiff_fst)
  exact hl.prodMk ((hf.comp contDiff_fst).add (hl.clm_apply contDiff_fst))

private def sheet (g : ℕ) (s : ℝ) (q : Plane × ℝ) : Space × ℝ :=
  (point q.1 (s * Real.sqrt (profile g q.1)),q.2)

private def sheetDomain (g : ℕ) : Set (Plane × ℝ) := {q | 0<profile g q.1}

private theorem sheet_diff (g : ℕ) (s : ℝ) : DifferentiableOn ℝ (sheet g s) (sheetDomain g) := by
  have h : Differentiable ℝ (fun q : Plane × ℝ => profile g q.1) :=
    ((profile_smooth g).differentiable (by simp)).comp differentiable_fst
  have hz := h.differentiableOn.sqrt (s:=sheetDomain g) (fun q hq => ne_of_gt hq)
  exact ((differentiable_fst.comp differentiable_fst).differentiableOn.prodMk
    ((differentiable_snd.comp differentiable_fst).differentiableOn.prodMk (hz.const_mul s))).prodMk
    differentiable_snd.differentiableOn

private def flat (q : Plane × ℝ) : Space × ℝ := (point q.1 0,q.2)

private def bad (g : ℕ) (f : Space → ℝ) : Set Parameter :=
  ((exceptional g f ∘ sheet g 1) '' sheetDomain g ∪
    (exceptional g f ∘ sheet g (-1)) '' sheetDomain g) ∪ range (exceptional g f ∘ flat)

private theorem contains (g : ℕ) (f : Space → ℝ) {p : Space} (hp : p∈surface g) (t : ℝ) :
    exceptional g f (p,t) ∈ bad g f := by
  have h : p.2.2^2=profile g (xy p) := sub_eq_zero.mp hp
  by_cases hz : p.2.2=0
  · right
    exact ⟨(xy p,t),congrArg (exceptional g f) (Prod.ext (by change point (xy p) 0=p; rw [←hz]; rfl) rfl)⟩
  · left
    have ht : (xy p,t)∈sheetDomain g := by change 0<profile g (xy p); rw [←h]; exact sq_pos_of_ne_zero hz
    have e := Real.sqrt_sq_eq_abs p.2.2
    rw [h] at e
    rcases le_total 0 p.2.2 with hpos|hneg
    · left; refine ⟨(xy p,t),ht,congrArg (exceptional g f) ?_⟩
      change (point (xy p) (1*Real.sqrt (profile g (xy p))),t)=(p,t)
      rw [one_mul,e,abs_of_nonneg hpos]; rfl
    · right; refine ⟨(xy p,t),ht,congrArg (exceptional g f) ?_⟩
      change (point (xy p) (-1*Real.sqrt (profile g (xy p))),t)=(p,t)
      rw [e,abs_of_nonpos hneg]; simp; rfl

private theorem dim_bad (g : ℕ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) : dimH (bad g f)≤3 := by
  have D := (exceptional_smooth g hf).differentiable (by simp)
  have rank : Module.finrank ℝ (Plane × ℝ)=3 := by simp [Plane,Module.finrank_prod]
  have small (s : ℝ) : dimH ((exceptional g f ∘ sheet g s) '' sheetDomain g)≤3 := by
    refine (D.comp_differentiableOn (sheet_diff g s)).dimH_image_le.trans ?_
    exact (dimH_mono (subset_univ _)).trans_eq (by rw [Real.dimH_univ_eq_finrank,rank]; norm_num)
  have E : Differentiable ℝ flat := by unfold flat point; fun_prop
  rw [bad,dimH_union,dimH_union,max_le_iff,max_le_iff]
  refine ⟨⟨small 1,small (-1)⟩,?_⟩
  simpa [rank] using (D.comp E).dimH_range_le

private theorem off_regular (g : ℕ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {a : Parameter}
    (ha : a ∉ bad g f) : Regular g (perturb f a) := by
  intro p hp hzero t H
  let L := fderiv ℝ f p
  have df : fderiv ℝ (perturb f a) p = L+a.1 :=
    ((((hf.differentiable (by simp) p).hasFDerivAt.add a.1.hasFDerivAt).sub_const a.2)).fderiv
  have eqn : t • fderiv ℝ (level g) p - L = a.1 := by rw [←H,df,add_sub_cancel_left]
  have e : exceptional g f (p,t)=a := by
    apply Prod.ext
    · exact eqn
    · change f p + (t • fderiv ℝ (level g) p-L) p=a.2
      rw [eqn]; exact sub_eq_zero.mp hzero
  exact ha (e ▸ contains g f hp t)

/-- Every neighborhood of zero contains affine perturbations giving a
regular zero on the surface, including at the edges of its two graph sheets. -/
theorem dense_regular (g : ℕ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Dense {a : Parameter | Regular g (perturb f a)} := by
  have rank : Module.finrank ℝ Parameter = 4 := by
    have L := (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=Space) (F':=ℝ)).finrank_eq
    rw [Module.finrank_prod,←L]
    simp [Space,Module.finrank_prod]
  apply (dense_compl_of_dimH_lt_finrank ((dim_bad g hf).trans_lt (by rw [rank]; norm_num))).mono
  exact fun _ h => off_regular g hf h

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.dense_regular
