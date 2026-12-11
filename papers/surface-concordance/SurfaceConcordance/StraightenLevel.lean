import SurfaceConcordance.StraightenBranches
import SurfaceConcordance.JetInputs

/-! The relative straightening theorem supplies only an embedding of
cylinders. The derivative on a constant-time slice is injective because
its product with the zero time derivative is that of the level embedding
on vectors of the form (v,0). -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Topology Filter
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]

/-- Restrict a level immersion to one time. The derivative comparison
works at the two end levels as well. -/
theorem slice_mfderiv_injective (b : S × I → X × ℝ)
    (sm : ContMDiff (cyl 2) raisedModel ∞ b)
    (inj : ∀ u, Function.Injective (mfderiv (cyl 2) (raisedModel.prod (𝓡∂ 1))
      (fun y : S × I => (b y,y.2)) u)) (t : I) (z : S) :
    Function.Injective (mfderiv (𝓡 2) raisedModel (fun y => b (y,t)) z) := by
  have md := sm.mdifferentiable (by simp) (z,t)
  have both := inj (z,t)
  rw [mfderiv_prodMk md mdifferentiableAt_snd,mfderiv_snd] at both
  intro v w e
  have d (a : TangentSpace (𝓡 2) z) := mfderiv_comp_apply z
    (g:=b) (f:=fun x => (x,t)) md (mdifferentiableAt_id.prodMk mdifferentiableAt_const) a
  simp only [mfderiv_prod_left] at d
  exact congrArg Prod.fst (both (a₁:=(v,0)) (a₂:=(w,0))
    (Prod.ext ((d v).symm.trans (e.trans (d w))) rfl))

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

/-- The level condition and the actual cylinder immersion imply every
slice is immersed. The rank theorem is applied only to maps from S to
X × ℝ, between manifolds without boundary. -/
theorem lifted_level_immersion (F : C(I × S,X × AddCircle (1:ℝ)))
    (imm : IsCircleImmersion (circleLevel F)) (h : C(I × S,ℝ))
    (lifts : ∀ u, (h u : AddCircle (1:ℝ)) = (F u).2) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 2)) raisedModel ∞ (fun y => ((F y).1,h y)) ∧
    ∀ t : I, IsImmersion (𝓡 2) raisedModel ∞ (fun z => ((F (t,z)).1,h (t,z))) := by
  let b (z : S × I) := ((F (z.2,z.1)).1,h (z.2,z.1))
  have regular (u : S × I) := (isCircleImmersion_iff_branches _).mp imm u
    (fun y => h (y.2,y.1)) (h.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
    (Eventually.of_forall (fun y => lifts (y.2,y.1)))
  have sm : ContMDiff (cyl 2) raisedModel ∞ b := fun u => (regular u).1.fst
  refine ⟨sm.comp (contMDiff_snd.prodMk contMDiff_fst),?_⟩
  intro t
  have ss : ContMDiff (𝓡 2) raisedModel ∞ (fun z => b (z,t)) :=
    sm.comp (contMDiff_id.prodMk contMDiff_const)
  apply IsImmersionOfComplement.isImmersion (F:=Euc 3)
  intro z
  exact External.interior_rank (𝓡 2) raisedModel (Euc 3)
    (by simp [Euc,Module.finrank_prod]) (fun y => b (y,t)) z
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall ss) (slice_mfderiv_injective b sm (fun u => (regular u).2) t z)
end SurfaceConcordance.Geometric
