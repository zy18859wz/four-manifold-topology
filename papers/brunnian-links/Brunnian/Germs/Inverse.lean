module

public import Brunnian.Geometry.Ambient
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Smooth inverses on a uniform neighborhood

An isotopy of germs need only be specified near the time axis.
We keep one common neighborhood of the spatial origin on which
every slice admits a smooth inverse on its image.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs

open Set Function Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Compactness in the time variable. -/
theorem uniform {P : ℝ → Set E → Prop}
    (mono : ∀ t {U W}, U ⊆ W → P t W → P t U)
    (localP : ∀ t ∈ Times, ∃ I ∈ 𝓝 t, ∃ U ∈ 𝓝 (0 : E), ∀ u ∈ I, P u U) :
    ∃ U ∈ 𝓝 (0 : E), ∀ t ∈ Times, P t U := by
  refine (show IsCompact Times from isCompact_Icc).induction_on
    (p := fun I => ∃ U ∈ 𝓝 (0 : E), ∀ u ∈ I, P u U)
    ⟨univ,univ_mem,fun t ht => False.elim ht⟩ ?_ ?_ ?_
  · rintro I J h ⟨U,hu,p⟩
    exact ⟨U,hu,fun t ht => p t (h ht)⟩
  · rintro I J ⟨U,hu,p⟩ ⟨W,hw,q⟩
    refine ⟨U ∩ W,inter_mem hu hw,fun t ht => ?_⟩
    exact ht.elim (fun h => mono t inter_subset_left (p t h))
      (fun h => mono t inter_subset_right (q t h))
  · intro t ht
    obtain ⟨I,hi,h⟩ := localP t ht
    exact ⟨I,mem_nhdsWithin_of_mem_nhds hi,h⟩

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Smooth inverse on an entire open neighborhood, including all orders
of differentiability on that same neighborhood. -/
theorem inverse_near {f : E → E} {U : Set E} {x : E} (hu : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hi : Injective (fderiv ℝ f x)) :
    ∃ W ∈ 𝓝 x, ∃ g : E → E, LeftInvOn g f W ∧ SmoothOn g (f '' W) := by
  have h := hf.contDiffAt (hu.mem_nhds hx)
  have p : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have surj : Surjective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x).toLinearMap)).mp hi
  have inv : (fderiv ℝ f x).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ⟨hi,surj⟩).toContinuousLinearEquiv,rfl⟩
  have near := (h.continuousAt_fderiv p).eventually inv.eventually_nhds
  obtain ⟨e,he⟩ := inv
  have d : HasFDerivAt f (e : E →L[ℝ] E) x := he.symm ▸ (h.differentiableAt p).hasFDerivAt
  let b := h.toOpenPartialHomeomorph f d p
  have sx : x ∈ b.source := h.mem_toOpenPartialHomeomorph_source d p
  obtain ⟨W,sub,op,xw⟩ := mem_nhds_iff.mp (inter_mem
    (b.open_source.mem_nhds sx) (inter_mem (hu.mem_nhds hx) near))
  let Z := b.target ∩ b.symm ⁻¹' W
  have oz : IsOpen Z := b.symm.continuousOn.isOpen_inter_preimage b.open_target op
  have im : f '' W ⊆ Z := by
    rintro _ ⟨z,hz,rfl⟩
    have sz : z ∈ b.source := (sub hz).1
    exact ⟨b.map_source sz,show b.symm (b z) ∈ W by rw [b.left_inv sz]; exact hz⟩
  refine ⟨W,op.mem_nhds xw,b.symm,fun z hz => b.left_inv (sub hz).1,?_⟩
  have smooth : ContDiffOn ℝ ∞ b.symm Z := by
    intro y hy
    have hW := sub (show b.symm y ∈ W from hy.2)
    have k := hf.contDiffAt (hu.mem_nhds hW.2.1)
    obtain ⟨A,hA⟩ := hW.2.2
    have dy : HasFDerivAt f (A : E →L[ℝ] E) (b.symm y) :=
      hA.symm ▸ (k.differentiableAt p).hasFDerivAt
    exact (b.contDiffAt_symm hy.1 dy k).contDiffWithinAt
  exact fun _ hy => ⟨Z,oz,im hy,b.symm,smooth,fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem injective_of_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (h : ∀ v, L v = 0 → v = 0) : Injective L := by
  intro x y hxy
  exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,hxy,sub_self]))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem joint_injective {F : ℝ × E → E} {t : ℝ} (d : DifferentiableAt ℝ F (t,0))
    (hd : Injective (fderiv ℝ (fun x => F (t,x)) 0)) :
    Injective (fderiv ℝ (fun z => (z.1,F z)) (t,0)) := by
  have d₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,(0 : E)))).prodMk d.hasFDerivAt
  have d₂ := d.hasFDerivAt.comp (0 : E) ((hasFDerivAt_const (𝕜 := ℝ) t (0 : E)).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)))
  rw [d₁.fderiv]
  apply injective_of_zero
  rintro ⟨u,x⟩ hx
  have hu : u = 0 := congrArg Prod.fst hx
  subst u
  have hz : fderiv ℝ F (t,0) (0,x) = 0 := congrArg Prod.snd hx
  have e : fderiv ℝ (fun x => F (t,x)) 0 x = 0 := by
    rw [show fderiv ℝ (fun x => F (t,x)) 0 = _ from d₂.fderiv]
    exact hz
  exact Prod.ext rfl (hd (e.trans (map_zero _).symm))

/-- Slice inverses may depend on time. Their spatial domain is uniform. -/
theorem inverse_slices {F : ℝ × E → E} {U : Set E} (hu : IsOpen U) (hz : (0 : E) ∈ U)
    (h : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hd : ∀ t ∈ Times, Injective (fderiv ℝ (fun x => F (t,x)) 0)) :
    ∃ W ∈ 𝓝 (0 : E), ∀ t ∈ Times, ∃ g : E → E,
      LeftInvOn g (fun x => F (t,x)) W ∧ SmoothOn g ((fun x => F (t,x)) '' W) := by
  apply uniform
  · rintro t W W' hW ⟨g,p,q⟩
    exact ⟨g,fun x hx => p (hW hx),q.mono (image_mono hW)⟩
  intro t ht
  have op : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hu
  have hmem : (t,(0 : E)) ∈ univ ×ˢ U := ⟨trivial,hz⟩
  have d := (h.contDiffAt (op.mem_nhds hmem)).differentiableAt (by simp)
  obtain ⟨W,w,g,p,q⟩ := inverse_near op hmem (contDiffOn_fst.prodMk h)
    (joint_injective d (hd t ht))
  obtain ⟨I,hi,V,hv,sub⟩ := mem_nhds_prod_iff.mp w
  refine ⟨I,hi,V,hv,fun u hI => ⟨fun y => (g (u,y)).2,?_,?_⟩⟩
  · intro x hx
    exact congrArg Prod.snd (p (sub (show (u,x) ∈ I ×ˢ V from ⟨hI,hx⟩)))
  · have a : SmoothOn (fun y : E => (u,y)) ((fun x => F (u,x)) '' V) :=
      .of_contDiff (contDiff_const.prodMk contDiff_id)
    apply (SmoothOn.of_contDiff contDiff_snd).comp _ (mapsTo_univ _ _)
    apply q.comp a
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(u,x),sub (show (u,x) ∈ I ×ˢ V from ⟨hI,hx⟩),rfl⟩

end Brunnian.Germs
