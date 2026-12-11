import SurfaceConcordance.PrescribedClass
import SurfaceConcordance.CircleLift
import SurfaceConcordance.RaisedLocus

/-! The embedded clause of Borodzik–Powell–Teichner I.2.1.
The circle is ℝ/ℤ. Its local coordinates are real lifts. No global real
lift or homotopy with values in the real product is part of the input. -/
noncomputable section
namespace SurfaceConcordance
open Manifold Topology Filter
open scoped Manifold ContDiff
namespace Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Both entire copies of the surface, in the source order used for tracks. -/
def circleEnds (S : Type*) : Set (S × I) := {z | z.2 = 0 ∨ z.2 = 1}

def circleStart {f g : C(S,X)} (H : f.Homotopy g) : C(S × I,(X × AddCircle (1:ℝ)) × I) :=
  ⟨fun z => ((H (z.2,z.1),0),z.2),
   ((H.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_const).prodMk continuous_snd⟩

def circleLevel (F : C(I × S,X × AddCircle (1:ℝ))) : C(S × I,(X × AddCircle (1:ℝ)) × I) :=
  ⟨fun z => (F (z.2,z.1),z.2),
   (F.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd⟩

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]

/-- In a real coordinate for the circle, the cylinder map is locally an
immersion. The lift is only required to project to the map near the point. -/
def IsCircleImmersion (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) : Prop :=
  ∀ u, ∃ v : S × I → ℝ,
    (∀ᶠ y in 𝓝 u, (v y : AddCircle (1:ℝ)) = (C y).1.2) ∧
    ContMDiffAt (cyl 2) (raisedModel.prod (𝓡∂ 1)) ∞
      (fun y => (((C y).1.1,v y),(C y).2)) u ∧
    Function.Injective (mfderiv (cyl 2) (raisedModel.prod (𝓡∂ 1))
      (fun y => (((C y).1.1,v y),(C y).2)) u)

/-- Differential definition of smooth embedding. No boundary transversality
or inverse-image conditions are imposed here. -/
def IsCircleEmbedding (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) : Prop :=
  IsEmbedding C ∧ IsCircleImmersion C

theorem isCircleImmersion_of_real [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    (A : C(S × I,X × I)) (h : C(S × I,ℝ))
    (imm : IsImmersion (cyl 2) (raisedModel.prod (𝓡∂ 1)) ∞ (Raised.map A h)) :
    IsCircleImmersion (Raised.circleMap A h) :=
  fun u => ⟨h,Eventually.of_forall fun _ => rfl,imm.contMDiff u,imm.mfderiv_injective (by simp) u⟩

/-- The input is a parametrized smooth embedding, with no restriction on
its interior clock other than the two end-level inverse-image conditions. -/
def IsCircleConcordance (f g : C(S,X)) (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) : Prop :=
  IsCircleEmbedding C ∧
  (∀ z, C (z,0) = ((f z,0),0)) ∧ (∀ z, C (z,1) = ((g z,0),1)) ∧
  (∀ u, (C u).2 = 0 ↔ u.2 = 0) ∧ (∀ u, (C u).2 = 1 ↔ u.2 = 1)

end Geometric
open Geometric

/-- Category B (recent preprint). Borodzik–Powell–Teichner, arXiv:2503.04348v1,
Theorem I.2.1, embedded clause, with A a surface, Y = X × ℝ/ℤ and k = 3.
Only the underlying relative homotopy of their deformation is retained. -/
axiom External.bpt_embedded {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
    {f g : C(S,X)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) (emb : IsCircleConcordance f g C) :
    ∃ F : C(I × S,X × AddCircle (1:ℝ)),
      ContinuousMap.HomotopicRel C (circleLevel F) (circleEnds S) ∧
      IsCircleEmbedding (circleLevel F)
end SurfaceConcordance
