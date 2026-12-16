module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Local normal form from a split derivative

The derivative of a map with a differentiable local left inverse splits.
Adding the complementary linear directions gives a map with invertible
derivative. Its local inverse straightens the original map.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere.Normal
open Set Function Topology Filter
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {U : Set E}

/-- Shrink the inverse function theorem neighborhood to one where both
directions of the same partial homeomorphism are smooth everywhere. -/
theorem inverse_open [CompleteSpace E] {e : E ≃L[ℝ] F}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : HasFDerivAt f (e : E →L[ℝ] F) x) :
    ∃ j : OpenPartialHomeomorph E F, (j : E → F) = f ∧ x ∈ j.source ∧
      ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  have hs := hf.contDiffAt (ho.mem_nhds hx)
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : (fderiv ℝ f x).IsInvertible := ⟨e,hd.fderiv.symm⟩
  have he : ∀ᶠ z in 𝓝 x, (fderiv ℝ f z).IsInvertible :=
    (hs.continuousAt_fderiv nz).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi)
  obtain ⟨V,hV,op,xv⟩ := mem_nhds_iff.mp he
  let j := hs.toOpenPartialHomeomorph f hd nz
  let k := j.restrOpen (U ∩ V) (ho.inter op)
  have hsub : k.source ⊆ U ∩ V := inter_subset_right
  have ck : ContDiffOn ℝ ∞ k k.source := hf.mono (hsub.trans inter_subset_left)
  refine ⟨k,rfl,⟨hs.mem_toOpenPartialHomeomorph_source hd nz,hx,xv⟩,ck,?_⟩
  intro y hy
  have hky := k.map_target hy
  have cky := ck.contDiffAt (k.open_source.mem_nhds hky)
  obtain ⟨b,hb⟩ := hV (hsub hky).2
  have der : HasFDerivAt k (b : E →L[ℝ] F) (k.symm y) := by
    rw [hb]
    exact (cky.differentiableAt nz).hasFDerivAt
  exact (k.contDiffAt_symm hy der cky).contDiffWithinAt

theorem split_derivative {g : F → E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (hl : g ∘ f =ᶠ[𝓝 x] id) :
    LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) := by
  have hd := hl.hasFDerivAt_iff.mp (hg.hasFDerivAt.comp x hf.hasFDerivAt)
  have he := hd.unique (hasFDerivAt_id x)
  exact fun u => DFunLike.congr_fun he u

abbrev Kernel (B : F →L[ℝ] E) := ↥(LinearMap.ker B.toLinearMap)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {A : E →L[ℝ] F} {B : F →L[ℝ] E}

/-- Split the target into the derivative's range and the kernel of its left inverse. -/
def splitting (h : LeftInverse B A) : (E × Kernel B) ≃L[ℝ] F := by
  let u := A.coprod (LinearMap.ker B.toLinearMap).subtypeL
  have proj (z : E × Kernel B) : B (u z) = z.1 := by
    change B (A z.1 + z.2.val) = _
    rw [map_add,h z.1,show B z.2.val = 0 from z.2.property,add_zero]
  have inj : Injective u := by
    intro z w hzw
    have e : z.1 = w.1 := by rw [← proj z,← proj w,hzw]
    change A z.1 + z.2.val = A w.1 + w.2.val at hzw
    rw [e] at hzw
    exact Prod.ext e (Subtype.ext (add_left_cancel hzw))
  have sur : Surjective u := by
    intro y
    have k : B (y - A (B y)) = 0 := by rw [map_sub,h _,sub_self]
    exact ⟨(B y,⟨y - A (B y),k⟩),add_sub_cancel _ _⟩
  exact (LinearEquiv.ofBijective u.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv

theorem splitting_apply (h : LeftInverse B A) (z : E × Kernel B) :
    splitting h z = A z.1 + z.2.val := rfl

/-- Coordinates on the target that send the original map to the linear
inclusion, locally at the chosen source point. -/
theorem straighten (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : HasFDerivAt f A x) (hl : LeftInverse B A) :
    ∃ j : OpenPartialHomeomorph F F, f x ∈ j.source ∧
      ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
      ∀ᶠ y in 𝓝 x, j (f y) = splitting hl (y,0) := by
  let e := splitting hl
  let T (z : E × Kernel B) := f z.1 + z.2.val
  let W : Set (E × Kernel B) := Prod.fst ⁻¹' U
  have hT : ContDiffOn ℝ ∞ T W :=
    (hf.comp contDiffOn_fst (fun _ hz => hz)).add
      ((LinearMap.ker B.toLinearMap).subtypeL.contDiff.comp contDiff_snd).contDiffOn
  have dT : HasFDerivAt T (e : (E × Kernel B) →L[ℝ] F) (x,0) := by
    have d := (hd.comp (x,(0 : Kernel B)) hasFDerivAt_fst).add
      ((LinearMap.ker B.toLinearMap).subtypeL.hasFDerivAt.comp (x,0) hasFDerivAt_snd)
    exact d
  let _ : CompleteSpace (E × Kernel B) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨j,hj,mem,sj,si⟩ := inverse_open (ho.preimage continuous_fst)
    (show (x,(0 : Kernel B)) ∈ W from hx) hT dT
  have key (y : E) : j (y,0) = f y := by
    rw [hj]
    exact add_zero _
  let k := j.symm.trans e.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨k,⟨?_,trivial⟩,?_,?_,?_⟩
  · rw [← key x]
    exact j.map_source mem
  · exact e.contDiff.comp_contDiffOn (si.mono inter_subset_left)
  · exact sj.comp e.symm.contDiff.contDiffOn (fun _ h => h.2)
  · have hz : ∀ᶠ y in 𝓝 x, (y,(0 : Kernel B)) ∈ j.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (j.open_source.mem_nhds mem)
    filter_upwards [hz] with y hy
    change e (j.symm (f y)) = e (y,0)
    rw [← key y,j.left_inv hy]

end Brunnian.StandardSphere.Normal
