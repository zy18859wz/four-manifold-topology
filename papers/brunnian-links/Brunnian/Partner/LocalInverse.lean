module

public import Brunnian.Partner.OpenImage
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Extending an embedding across the edge in coordinates

Differentiating the left inverse on a set of unique differentiability
makes the ambient derivative of any smooth extension invertible. The
inverse function theorem then gives a smooth ambient diffeomorphism on
smaller neighborhoods.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology
open scoped ContDiff

variable {A B U : Region} {p f : V → V} {x : V}

theorem unit_derivative (h : IsEmb f A B) (hx : x ∈ A)
    (ha : UniqueDiffWithinAt ℝ A x) (hp : ContDiffAt ℝ ∞ p x)
    (he : f =ᶠ[𝓝[A] x] p) : IsUnit (fderiv ℝ p x) := by
  have e : f x = p x := mem_of_mem_nhdsWithin hx he
  obtain ⟨g,lg,hg⟩ := h.inverse
  have hm : p x ∈ f '' A := ⟨x,hx,e⟩
  obtain ⟨Z,hz,hxZ,q,hq,eq⟩ := hg _ hm
  have hq' := hq.contDiffAt (hz.mem_nhds hxZ)
  have eg : id =ᶠ[𝓝[A] x] q ∘ p := by
    filter_upwards [self_mem_nhdsWithin,he,mem_nhdsWithin_of_mem_nhds
      (hp.continuousAt.preimage_mem_nhds (hz.mem_nhds hxZ))] with y hy ey hyz
    change f y = p y at ey
    exact (lg hy).symm.trans ((congrArg g ey).trans (eq ⟨⟨y,hy,ey⟩,hyz⟩))
  have dg := (hq'.differentiableAt (by simp)).hasFDerivAt
  have df := (hp.differentiableAt (by simp)).hasFDerivAt
  have di := (dg.comp x df).hasFDerivWithinAt.congr_of_eventuallyEq eg
    (mem_of_mem_nhdsWithin hx eg)
  have de := ha.eq di (hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt
  have inv : LeftInverse (fderiv ℝ q (p x)) (fderiv ℝ p x) := fun z =>
    DFunLike.congr_fun de z
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨inv.injective,
    LinearMap.injective_iff_surjective.mp inv.injective⟩

theorem ambient_inverse (hu : IsOpen U) (hx : x ∈ U)
    (hp : ContDiffOn ℝ ∞ p U) (hi : IsUnit (fderiv ℝ p x)) :
    ∃ W : Region, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsOpen (p '' W) ∧ IsDiff p W (p '' W) := by
  have good (y) (hy : y ∈ U) (hd : IsUnit (fderiv ℝ p y)) :
      ∃ e : V ≃L[ℝ] V, HasFDerivAt p (e : V →L[ℝ] V) y := by
    obtain ⟨u,eu⟩ := hd
    refine ⟨ContinuousLinearEquiv.ofUnit u,?_⟩
    change HasFDerivAt p (u : V →L[ℝ] V) y
    rw [eu]
    exact ((hp.contDiffAt (hu.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e,he⟩ := good x hx hi
  have df := (hp.contDiffAt (hu.mem_nhds hx)).hasStrictFDerivAt he (by simp)
  let d := df.toOpenPartialHomeomorph p
  let W := d.source ∩ (U ∩ (fderiv ℝ p) ⁻¹' {a | IsUnit a})
  have hw : IsOpen W := d.open_source.inter
    ((hp.continuousOn_fderiv_of_isOpen hu (by simp)).isOpen_inter_preimage hu Units.isOpen)
  have hw' : IsOpen (p '' W) := d.isOpen_image_of_subset_source hw inter_subset_left
  have s : W ⊆ U := fun _ h => h.2.1
  refine ⟨W,hw,⟨df.mem_toOpenPartialHomeomorph_source,hx,hi⟩,s,hw',IsEmb.onto_image
    (Y := univ) ⟨mapsTo_univ _ _,fun _ hy => ⟨_,hu,s hy,_,hp,fun _ _ => rfl⟩,d.symm,
      fun _ hy => d.left_inv hy.1,?_⟩⟩
  have hsm : ContDiffOn ℝ ∞ d.symm (p '' W) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨l,hl⟩ := good y hy.2.1 hy.2.2
    have ey : d.symm (p y) = y := d.left_inv hy.1
    have h₀ : p y ∈ d.target := d.map_source hy.1
    exact (d.contDiffAt_symm (f₀' := l) h₀ (by rw [ey]; exact hl)
      (by rw [ey]; exact hp.contDiffAt (hu.mem_nhds (s hy)))).contDiffWithinAt
  exact fun _ hy => ⟨_,hw',hy,_,hsm,fun _ _ => rfl⟩

end Brunnian.Partner
