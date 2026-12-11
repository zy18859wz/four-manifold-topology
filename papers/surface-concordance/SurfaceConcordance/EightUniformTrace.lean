import SurfaceConcordance.EightUniformMotion

/-! The lift of a smooth family of immersions is smooth and immersive.
For the isotopy application we establish injectivity separately. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {E F Y : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace Y]
    [ChartedSpace (Euc 4) E] [ChartedSpace (Euc 4) F] [ChartedSpace (Euc 4) Y]
    [IsManifold (𝓡 4) ∞ E] [IsManifold (𝓡 4) ∞ F] [IsManifold (𝓡 4) ∞ Y]
    [T2Space F] [SecondCountableTopology F]

/-- The cylinder is smooth jointly in space and time. The relative set
can be a disk or a single marked point. -/
def IsotopyOn (R : Set S) (u v : C(S,E)) : Prop :=
  ∃ H : C(S × I,E), (∀ x,H (x,0) = u x) ∧ (∀ x,H (x,1) = v x) ∧
    (∀ x ∈ R,∀ t,H (x,t) = u x) ∧ ContMDiff (cyl 2) (𝓡 4) ∞ H ∧
    ∀ t, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x => H (x,t))

theorem trace_smooth (q : C(F,Y)) (dq : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ q)
    (A : C(S × I,E)) (B : C(S × I,F)) (j : E → Y)
    (eq : ∀ z,q (B z) = j (A z))
    (loc : ∀ z,IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j (A z))
    (sm : ContMDiff (cyl 2) (𝓡 4) ∞ A)
    (emb : ∀ t,IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x => A (x,t)))
    (inj : ∀ t,Function.Injective (fun x => B (x,t))) :
    ContMDiff (cyl 2) (𝓡 4) ∞ B ∧
    ∀ t,IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x => B (x,t)) := by
  have proj : ContMDiff (cyl 2) (𝓡 4) ∞ ((q : F → Y) ∘ B) := by
    rw [show (q : F → Y) ∘ B = j ∘ A from funext eq]
    exact fun z => (loc z).contMDiffAt.comp z (sm z)
  have sb : ContMDiff (cyl 2) (𝓡 4) ∞ B := by
    intro z
    have d := dq (B z)
    apply (d.contMDiffAt_localInverse.comp z (f:=(q : F → Y) ∘ B) (proj z)).congr_of_eventuallyEq
    filter_upwards [B.continuous.continuousAt.eventually d.localInverse_eventuallyEq_left]
      with u hu using hu.symm
  refine ⟨sb,?_⟩
  intro t
  let a := fun x => A (x,t)
  let b := fun x => B (x,t)
  have s : ContMDiff (𝓡 2) (𝓡 4) ∞ b :=
    sb.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨?_,(s.continuous.isClosedEmbedding (inj t)).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro x
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) b x
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall s)
  have e : (q : F → Y) ∘ b = j ∘ a := funext fun y => eq (y,t)
  have d := mfderiv_comp x (dq.contMDiff.mdifferentiable (by simp) (b x))
    (s.mdifferentiable (by simp) x)
  have dl := loc (x,t)
  rw [e,mfderiv_comp x (dl.mdifferentiableAt (by simp))
    ((emb t).contMDiff.mdifferentiable (by simp) x)] at d
  intro u v h
  have w := congrArg (mfderiv (𝓡 4) (𝓡 4) q (b x)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← d] at w
  exact (emb t).isImmersion.mfderiv_injective (by simp) x
    ((dl.mfderivToContinuousLinearEquiv (by simp)).injective w)

end SurfaceConcordance.Sum.Glue.Six.History
