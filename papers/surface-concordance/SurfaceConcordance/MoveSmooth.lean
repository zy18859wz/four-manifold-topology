import SurfaceConcordance.MovePatch
import SurfaceConcordance.JetInputs
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Icc

/-! The global regular homotopy and its pointwise immersion charts. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
open Manifold
variable (B : Patch f) [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]

def realSurface (u : Plane) := B.j (u.1,u.2)
def realSpace (v : FourSpace) := B.P (v.1,v.2)

/-- A smooth étale parametrization in unwrapped real coordinates. -/
structure Etale {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] (p : D → Y) : Prop where
  smooth : ContMDiff 𝓘(ℝ,D) (𝓡 n) ∞ p
  inverse : ∀ x, ∃ q : Y → D, ContMDiffAt (𝓡 n) 𝓘(ℝ,D) ∞ q (p x) ∧ q (p x) = x ∧
    p ∘ q =ᶠ[𝓝 (p x)] id ∧ q ∘ p =ᶠ[𝓝 x] id

structure Smooth : Prop where
  surface : Etale (n:=2) B.realSurface
  space : Etale (n:=4) B.realSpace

namespace Etale
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] {p : D → Y}

theorem onto (hp : Etale (n:=n) p) (x : D) :
    Function.Surjective (mfderiv 𝓘(ℝ,D) (𝓡 n) p x) := by
  obtain ⟨q,hq,e,r,_⟩ := hp.inverse x
  intro v
  refine ⟨mfderiv (𝓡 n) 𝓘(ℝ,D) q (p x) v,?_⟩
  have d := mfderiv_comp_apply_of_eq (p x) (hp.smooth.mdifferentiable (by simp) x)
    (hq.mdifferentiableAt (by simp)) e v
  rw [r.mfderiv_eq (I:=𝓡 n) (I':=𝓡 n),mfderiv_id] at d
  exact d.symm

theorem injective (hp : Etale (n:=n) p) (x : D) :
    Function.Injective (mfderiv 𝓘(ℝ,D) (𝓡 n) p x) := by
  obtain ⟨q,hq,_,_,l⟩ := hp.inverse x
  have d := mfderiv_comp x (hq.mdifferentiableAt (by simp))
    (hp.smooth.mdifferentiable (by simp) x)
  rw [l.mfderiv_eq (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,D)),mfderiv_id] at d
  intro v w h
  have c := congrArg (mfderiv (𝓡 n) 𝓘(ℝ,D) q (p x)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← d] at c
  exact c
end Etale

theorem chart_point (z : S) (hz : z ∈ range B.j) : ∃ x : Plane, B.realSurface x = z := by
  obtain ⟨⟨x,s⟩,rfl⟩ := hz
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(t,s),rfl⟩

theorem formula (t : I) (x : Plane) :
    B.move (B.realSurface x,t) =
      B.realSpace (unwrappedMove cutoff 1 1 (collaredTime t) x) :=
  B.on_patch _ _

variable [T2Space S]
theorem smooth (h : B.Smooth) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) :
    ContMDiff (cyl 2) (𝓡 4) ∞ B.move := by
  rintro ⟨z,t⟩
  by_cases hz : z ∈ range B.j
  · obtain ⟨x,rfl⟩ := B.chart_point _ hz
    obtain ⟨q,hq,_,inv,_⟩ := h.surface.inverse x
    have tm : ContMDiff (cyl 2) 𝓘(ℝ,ℝ) ∞ (fun w : S × I => collaredTime w.2) :=
      collaredTime_smooth.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    have localpair : ContMDiffAt (cyl 2) 𝓘(ℝ,ℝ × Plane) ∞
        (fun w : S × I => (collaredTime w.2,q w.1)) (B.realSurface x,t) := by
      apply (contMDiffAt_prod_module_iff _).mpr
      exact ⟨tm _, hq.comp (B.realSurface x,t) (f:=Prod.fst) contMDiffAt_fst⟩
    have b := (h.space.smooth.comp (unwrappedMove_smooth cutoff_smooth 1 1).contMDiff).contMDiffAt.comp _ localpair
    apply b.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt (x:=(B.realSurface x,t))).eventually inv] with w hw
    exact (congrArg (fun y => B.move (y,w.2)) hw.symm).trans (B.formula _ _)
  have no : z ∉ B.active := fun ⟨u,_,e⟩ => hz ⟨u,e⟩
  apply ((sf.comp contMDiff_fst).contMDiffAt (x:=(z,t))).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.continuousAt (x:=(z,t))).eventually
    (B.active_compact.isClosed.isOpen_compl.mem_nhds no)] with w hw
  exact B.stationary w.1 w.2 hw

variable (h : B.Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
include h ef

theorem rank (t : I) (z : S) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 4) (fun y => B.move (y,t)) z) := by
  by_cases hz : z ∈ range B.j
  · obtain ⟨x,rfl⟩ := B.chart_point _ hz
    let m := unwrappedMove cutoff 1 1 (collaredTime t)
    let g := fun z => B.move (z,t)
    have sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g :=
      (B.smooth h ef.contMDiff).comp (contMDiff_id.prodMk contMDiff_const)
    have hm : ContDiff ℝ ∞ m := (unwrappedMove_smooth cutoff_smooth 1 1).comp
      (contDiff_const.prodMk contDiff_id)
    have d := mfderiv_comp x (sg.mdifferentiable (by simp) (B.realSurface x))
      (h.surface.smooth.mdifferentiable (by simp) x)
    rw [show g ∘ B.realSurface = B.realSpace ∘ m from funext (B.formula t),
      mfderiv_comp x (h.space.smooth.mdifferentiable (by simp) (m x))
        (hm.contMDiff.mdifferentiable (by simp) x)] at d
    intro v w eq
    obtain ⟨a,rfl⟩ := h.surface.onto x v
    obtain ⟨b,rfl⟩ := h.surface.onto x w
    change mfderiv (𝓡 2) (𝓡 4) g _ _ = mfderiv (𝓡 2) (𝓡 4) g _ _ at eq
    have k (u : TangentSpace 𝓘(ℝ,Plane) x) := congrArg
      (fun l : TangentSpace 𝓘(ℝ,Plane) x →L[ℝ] TangentSpace (𝓡 4) (B.realSpace (m x)) => l u) d
    have e := h.space.injective (m x) ((k a).trans (eq.trans (k b).symm))
    rw [mfderiv_eq_fderiv] at e
    have ab : a = b := unwrappedMove_injective_derivative (cutoff_smooth.differentiable (by simp))
      1 1 (collaredTime t) x e
    rw [ab]
  have no : z ∉ B.active := fun ⟨u,_,e⟩ => hz ⟨u,e⟩
  have e : (fun y => B.move (y,t)) =ᶠ[𝓝 z] f := by
    filter_upwards [B.active_compact.isClosed.isOpen_compl.mem_nhds no] with w hw
    exact B.stationary _ _ hw
  rw [e.mfderiv_eq (I:=𝓡 2) (I':=𝓡 4)]
  exact ef.isImmersion.mfderiv_injective (by simp) z

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

theorem immersion (t : I) :
    IsImmersion (𝓡 2) (𝓡 4) ∞ (fun y => B.move (y,t)) := by
  have ss : ContMDiff (𝓡 2) (𝓡 4) ∞ (fun y => B.move (y,t)) :=
    (B.smooth h ef.contMDiff).comp (contMDiff_id.prodMk contMDiff_const)
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro z
  exact External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ z
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall ss) (B.rank h ef t z)

theorem embedding [CompactSpace S] {t : I} (ht : t ≠ middle) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun y => B.move (y,t)) :=
  ⟨B.immersion h ef t, ((B.immersion h ef t).contMDiff.continuous.isClosedEmbedding
    (B.inj_slice ef.isEmbedding.injective ht)).isEmbedding⟩
end Patch
end SurfaceConcordance.Band


