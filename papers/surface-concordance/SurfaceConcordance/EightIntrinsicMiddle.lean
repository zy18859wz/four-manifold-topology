import SurfaceConcordance.EightIntrinsicNeat

/-! The central collar gives an open patch in the embedded surface,
and the whole compact band lies inside the constructed tubular chart. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open GraphBuild.Cyclic (sample sample_cont toAnn toAnn_val)
variable {S X M : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace M]
  {B : C(Klein.Mobius,M)} {f : C(S,X)} {e : C(M × ℝ,X)}

def band (e : C(M × ℝ,X)) (B : C(Klein.Mobius,M)) : C(Klein.Mobius,X) :=
  ⟨fun z => e (B z,0),by fun_prop⟩

theorem entire : locus e (draw B) = range (band e B) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,rfl⟩
    exact ⟨sample x,rfl⟩
  rintro ⟨a,rfl⟩
  obtain ⟨⟨r,t⟩,rfl⟩ := Klein.reflect.surj a
  let x : Cylinder := (t,1-2*r.val)
  have hx : x ∈ strip := ⟨trivial,by dsimp [x]; linarith [r.property.2],
    by dsimp [x]; linarith [r.property.1]⟩
  have eq : toAnn x = (r,t) := Prod.ext
    (Subtype.ext (by rw [toAnn_val hx]; dsimp [x]; ring)) rfl
  refine ⟨draw B x,⟨x,hx,rfl⟩,?_⟩
  change e (B (Klein.reflect.q (toAnn x)),0) = e (B (Klein.reflect.q (r,t)),0)
  rw [eq]

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 3) M]

theorem contains {P : Patch f} {O : Set X} (h : Adapted P e (draw B) O)
    (hb : NeatBand (draw B) (trace e f)) :
    range (band e B) ⊆ range P.P := by
  rw [← entire]
  obtain ⟨u,one,rad⟩ := h.radial
  have positive (x : Cylinder) (hx : x.2 ∈ Icc (0:ℝ) 1) : e (draw B x,0) ∈ range P.P := by
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one u.smooth.continuous.continuousOn
      (show x.2 ∈ Icc (u 0) (u 1) by rwa [u.zero,one])
    exact ⟨(x.1,0,t,0),by rw [rad _ _ ht,eq]⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases p : 0 ≤ x.2
  · exact positive x ⟨p,hx.2.2⟩
  have eq := (hb.fib x hx _ (twist_strip x hx)).mpr (.inr rfl)
  rw [eq]
  exact positive (twist x) ⟨neg_nonneg.mpr (le_of_not_ge p),(twist_strip x hx).2.2⟩

omit [ChartedSpace (Euc 2) S] in
theorem middle (cut : B ⁻¹' trace e f = range Klein.rim)
    (collars : Collars (trace e f) B)
    (loc : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ e) :
    MiddleCollar e f (draw B) := by
  intro y hy
  change f y ∈ locus e (draw B) at hy
  rw [entire] at hy
  obtain ⟨x,hx⟩ := hy
  have bx : x ∈ range Klein.rim := by rw [← cut]; exact ⟨y,hx.symm⟩
  obtain ⟨u,z,du,_,uz,ts,_⟩ := collars x bx
  let j : Plane →L[ℝ] Triple :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have js : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,Triple) ∞ j := j.contDiff.contMDiff
  have ji : Function.Injective j := by
    intro a b eq
    exact Prod.ext (congrArg (fun w : Triple => w.1) eq) (congrArg (fun y : Triple => y.2.1) eq)
  let k : M → M × ℝ := fun p => (p,0)
  have ks : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ k :=
    contMDiff_id.prodMk contMDiff_const
  have ki (x) : Function.Injective (mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,ℝ)) k x) := by
    have proj : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 3) ∞ (Prod.fst : M × ℝ → M) := contMDiff_fst
    have eq := mfderiv_comp x (proj.mdifferentiable (by simp) (k x)) (ks.mdifferentiable (by simp) x)
    rw [show (Prod.fst : M × ℝ → M) ∘ k = id from rfl,mfderiv_id] at eq
    intro a b z
    have h := congrArg (mfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 3) Prod.fst (k x)) z
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← eq] at h
    exact h
  have uk := ks.comp du.contMDiff
  have jk := uk.comp js
  refine ⟨e ∘ ((k ∘ u) ∘ j),loc.contMDiff.comp jk,?_,?_,?_,fun a => ⟨u (j a),rfl⟩⟩
  · intro a
    rw [mfderiv_comp a (loc.contMDiff.mdifferentiable (by simp) _) (jk.mdifferentiable (by simp) a),
      mfderiv_comp a (uk.mdifferentiable (by simp) _) (js.mdifferentiable (by simp) a),
      mfderiv_comp _ (ks.mdifferentiable (by simp) _) (du.contMDiff.mdifferentiable (by simp) _),
      mfderiv_eq_fderiv,j.hasFDerivAt.fderiv]
    exact ((loc _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (((ki _).comp ((du _).mfderivToContinuousLinearEquiv (by simp)).injective).comp ji)
  · have zs : u z ∈ trace e f := by rw [uz]; exact ⟨y,hx.symm⟩
    have eq : j (z.1,z.2.1) = z := Prod.ext rfl (Prod.ext rfl ((ts z).mp zs).symm)
    refine ⟨(z.1,z.2.1),?_⟩
    change e (u (j (z.1,z.2.1)),0) = _
    rw [eq,uz]
    exact hx
  · rintro _ ⟨a,rfl⟩
    exact (ts (j a)).mpr rfl

end SurfaceConcordance.Band.Intrinsic
