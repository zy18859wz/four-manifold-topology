import SurfaceConcordance.SumFormula
import SurfaceConcordance.CohomInduced

/-! Proposition 6.2. The argument uses no restriction on the new
fundamental groups. The isomorphism is linear over the ambient group ring.
The same identification of the old factor works for every surface. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Geometric Representation FreeFactorAction
open scoped MonoidAlgebra Manifold ContDiff
universe u

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] [T2Space Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    {HW : Type*} [TopologicalSpace HW] [ChartedSpace HW W]
    [ConnectedSpace W] (J : ModelWithCorners ℝ (Euc 4) HW)
    (asph : HasContractibleCover Z) (D : Decomposition W w Z z P p Old)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] (o : OrientedAtlas 2 S) (s : S)

include J asph D o in
theorem connectedSum_H1 (ρ : FundamentalGroup S s →* FundamentalGroup W w)
    (hinj : Function.Injective ρ) (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus s g)
    (inside : ρ.range ≤ Old) : H1Vanishing ((piTwoRep W w).comp ρ) := by
  obtain ⟨_,K,e,sep,η,comm⟩ := connectedSum_formula asph D J
  exact induced_H1_vanishing o s ρ hinj g hg genus Old inside K
    (fun i => (piTwoRep (P i) (p i)).comp (e i).toMonoidHom)
    sep (piTwoRep W w) η comm

include J asph D in
theorem proposition_6_2 :
    Nonempty ((piTwoRep W w).asModule ≃ₗ[ℤ[FundamentalGroup W w]]
      (action D.factor D.coefficient).asModule) ∧
    ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace (Euc 2) S]
      [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S], OrientedAtlas 2 S →
      ∀ (s : S) (g : ℕ), 1 ≤ g → HasSurfaceGenus s g →
      ∀ (ρ : FundamentalGroup S s →* FundamentalGroup W w), Function.Injective ρ →
      ρ.range ≤ Old → H1Vanishing ((piTwoRep W w).comp ρ) := by
  refine ⟨D.module_iso asph J,?_⟩
  intro S _ _ _ _ _ _ _ o s g hg genus ρ hinj inside
  exact connectedSum_H1 J asph D o s ρ hinj g hg genus inside

end SurfaceConcordance.Sum
