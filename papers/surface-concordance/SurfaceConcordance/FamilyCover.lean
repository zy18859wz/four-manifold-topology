import SurfaceConcordance.FamilySheet
import SurfaceConcordance.FamilyEnumeration

/-! The same lifts of all members are related by smooth isotopies in
any smooth covering which separates the two centre points of each band. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)
    [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    (i : C(X,W)) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)

/-- The spatial lift, taken with the compatible initial lift of member L. -/
def passage : C(S × I,E) :=
  ((track B L R disj sm ef).intoAmbient i).liftFrom p hp
    (sheet B disj L sm ef i p hp F hf) (projects B disj L sm ef i p hp F hf)

theorem passage_projects (z : S × I) :
    p (passage B disj L R sm ef i p hp F hf z) = i (draw B L R z) :=
  ((track B L R disj sm ef).intoAmbient i).liftFrom_projects p hp _ (projects B disj L sm ef i p hp F hf) z

theorem separated_over (n : ℕ+)
    (away : (B n).tubeLift i p hp F hf (center 0) ≠ (B n).tubeLift i p hp F hf (center half))
    (x : UnitAddCircle) :
    (B n).tubeLift i p hp F hf (center x) ≠ (B n).tubeLift i p hp F hf (center (x+half)) := by
  intro eq
  let Q := (B n).tubeLift i p hp F hf
  have comm : Q ∘ deck = Q := by
    apply hp.eq_of_comp_eq (Q.continuous.comp (by unfold deck; fun_prop)) Q.continuous _ (center x)
    · simpa only [Function.comp_apply,deck,center,neg_zero] using eq.symm
    funext y
    change p ((B n).tubeLift i p hp F hf (deck y)) = p ((B n).tubeLift i p hp F hf y)
    rw [Patch.tube_proj,Patch.tube_proj]
    exact congrArg i (((B n).fibers _ _).mpr (Or.inr (deck_involutive y).symm))
  apply away
  simpa only [Function.comp_apply,deck,center,neg_zero,zero_add] using (congrFun comm (center 0)).symm

theorem passage_injective (hi : Function.Injective i)
    (away : ∀ n, (B n).tubeLift i p hp F hf (center 0) ≠ (B n).tubeLift i p hp F hf (center half))
    (r : I) : Function.Injective (fun z => passage B disj L R sm ef i p hp F hf (z,r)) := by
  intro z w eq
  by_contra ne
  let P := passage B disj L R sm ef i p hp F hf
  have e : draw B L R (z,r) = draw B L R (w,r) := hi
    ((passage_projects B disj L R sm ef i p hp F hf (z,r)).symm.trans
      ((congrArg p eq).trans (passage_projects B disj L R sm ef i p hp F hf (w,r))))
  obtain ⟨n,x,a,b⟩ := pairs B disj L R ef.isEmbedding.injective (z:=(z,r)) (w:=(w,r))
    (fun h => ne (congrArg Prod.fst h)) (Prod.ext e rfl)
  change P (z,r) = P (w,r) at eq
  rw [a,b] at eq
  exact separated_over B i p hp F hf n.val (away n.val) x
    ((hit B disj L R sm ef i p hp F hf n.val n.property x).symm.trans
    (eq.trans (hit B disj L R sm ef i p hp F hf n.val n.property (x+half))))

variable [ChartedSpace (Euc 4) E] [ChartedSpace (Euc 4) W]
    (ei : IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ i)
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)

include ei dp in
theorem passage_smooth :
    ContMDiff (cyl 2) (𝓡 4) ∞ (passage B disj L R sm ef i p hp F hf) := by
  let A := passage B disj L R sm ef i p hp F hf
  have smp : ContMDiff (cyl 2) (𝓡 4) ∞ ((p : E → W) ∘ A) := by
    rw [show (p : E → W) ∘ A = i ∘ draw B L R from
      funext (passage_projects B disj L R sm ef i p hp F hf)]
    exact ei.contMDiff.comp (smooth B disj L R sm ef)
  intro z
  have d := dp (A z)
  apply (d.contMDiffAt_localInverse.comp z (f:=(p : E → W) ∘ A) (smp z)).congr_of_eventuallyEq
  filter_upwards [A.continuous.continuousAt.eventually d.localInverse_eventuallyEq_left]
    with u hu using hu.symm

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ E] [IsManifold (𝓡 4) ∞ X]
    [IsManifold (𝓡 4) ∞ W] [SecondCountableTopology S] [SecondCountableTopology E]
    [T2Space E] [CompactSpace S]

include ei dp in
theorem passage_embedding
    (away : ∀ n, (B n).tubeLift i p hp F hf (center 0) ≠ (B n).tubeLift i p hp F hf (center half))
    (r : I) : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞
      (fun z => passage B disj L R sm ef i p hp F hf (z,r)) := by
  let A := fun z => passage B disj L R sm ef i p hp F hf (z,r)
  let g := fun z => draw B L R (z,r)
  have sa : ContMDiff (𝓡 2) (𝓡 4) ∞ A :=
    (passage_smooth B disj L R sm ef i p hp F hf ei dp).comp
      (contMDiff_id.prodMk contMDiff_const)
  have sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g :=
    (smooth B disj L R sm ef).comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨?_,(sa.continuous.isClosedEmbedding
    (passage_injective B disj L R sm ef i p hp F hf ei.isEmbedding.injective away r)).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro z
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) A z
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall sa)
  have eq : (p : E → W) ∘ A = i ∘ g := funext (fun y => passage_projects B disj L R sm ef i p hp F hf (y,r))
  have d := mfderiv_comp z (dp.contMDiff.mdifferentiable (by simp) (A z))
    (sa.mdifferentiable (by simp) z)
  rw [eq,mfderiv_comp z (ei.contMDiff.mdifferentiable (by simp) (g z))
    (sg.mdifferentiable (by simp) z)] at d
  intro u v h
  have c := congrArg (mfderiv (𝓡 4) (𝓡 4) p (A z)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← d] at c
  exact slice_rank B disj L R sm ef r z (ei.isImmersion.mfderiv_injective (by simp) (g z) c)

include ei dp in
/-- A smooth isotopy between the same compatible lifts for every pair.
The map is the actual lift of the simultaneous regular homotopy. -/
theorem lifted_isotopy
    (away : ∀ n, (B n).tubeLift i p hp F hf (center 0) ≠ (B n).tubeLift i p hp F hf (center half)) :
    ∃ A : C(S × I,E), (∀ z, p (A z) = i (draw B L R z)) ∧
      (∀ z, A (z,0) = sheet B disj L sm ef i p hp F hf z) ∧
      (∀ z, A (z,1) = sheet B disj R sm ef i p hp F hf z) ∧
      ContMDiff (cyl 2) (𝓡 4) ∞ A ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => A (z,r)) := by
  exact ⟨passage B disj L R sm ef i p hp F hf,passage_projects B disj L R sm ef i p hp F hf,
    ((track B L R disj sm ef).intoAmbient i).liftFrom_start p hp _
      (projects B disj L sm ef i p hp F hf),
    fun z => DFunLike.congr_fun (terminal B disj L R sm ef i p hp F hf) z,
    passage_smooth B disj L R sm ef i p hp F hf ei dp,
    passage_embedding B disj L R sm ef i p hp F hf ei dp away⟩

end SurfaceConcordance.Band.Family
