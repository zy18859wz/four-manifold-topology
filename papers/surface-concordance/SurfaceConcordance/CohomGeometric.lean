import SurfaceConcordance.CohomQuotient
import SurfaceConcordance.Theorem61
import SurfaceConcordance.SumPresentation

/-! The two geometric statements with actual singular cohomology groups.
The chosen comparison paths only give coordinates on the coefficient fibers. -/
noncomputable section
namespace SurfaceConcordance
open scoped Manifold ContDiff MonoidAlgebra
universe u
namespace Geometric
open Topology SmoothInterior
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f : C(S,space J W)} {v : S} {w : W} (hw : w ∈ J.interior W) {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
  (o : InteriorOrientation J W) (ef : InteriorEmbedding J f)

theorem theorem_6_1_singular {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (coh : Subsingleton (LocalOne.H1 (LocalOne.marking v)
      ((piTwoRep W w).comp (surfaceHom ((inclusion J W).comp f) v b)))) :
    indeterminacyInAmbient J hw C ef =
      (sphereHom J hw o (surfaceImage ((inclusion J W).comp f) v b)).range ∧
    ∀ γ : Path (C.preferred ((inclusion J W).comp f) v b) (C.preferred ((inclusion J W).comp f) v b),
      ∃ α : PiThree W w, ambientMarkedValue J C ef ef (loopRepresentative J C γ) =
        sphereHom J hw o (surfaceImage ((inclusion J W).comp f) v b) α :=
  theorem_6_1 J hw C o ef hn genus pi
    ((LocalOne.vanishing_iff _ _ (LocalOne.marking_base v)).mp coh)

end Geometric

namespace Sum
open Geometric Monoid.CoprodI
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] [T2Space Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (D : Decomposition W w Z z P p Old)
    {HW : Type*} [TopologicalSpace HW] [ChartedSpace HW W] [ConnectedSpace W]
    (J : ModelWithCorners ℝ (Euc 4) HW) (asph : HasContractibleCover Z)

include J asph D in
theorem proposition_6_2_singular :
    (∃ e : Monoid.CoprodI (groups z p) ≃* FundamentalGroup W w,
      ∀ i g, e (of (M:=groups z p) (i:=i) g) = D.into i g) ∧
    Nonempty ((piTwoRep W w).asModule ≃ₗ[ℤ[FundamentalGroup W w]]
      (action D.factor D.coefficient).asModule) ∧
    ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace (Euc 2) S]
      [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S], OrientedAtlas 2 S →
      ∀ (s : S) (g : ℕ), 1 ≤ g → HasSurfaceGenus s g →
      ∀ (ρ : FundamentalGroup S s →* FundamentalGroup Z z), Function.Injective ρ →
      let _ := chart_pathConnected (M:=S) (𝓡 2)
      Subsingleton (LocalOne.H1 (LocalOne.marking s)
        ((piTwoRep W w).comp (D.fillOld.into.comp ρ))) := by
  obtain ⟨e,iso,vanish⟩ := proposition_6_2_presented D J asph
  refine ⟨e,iso,?_⟩
  intro S _ _ _ _ _ _ _ o s g hg genus ρ hinj
  let _ := chart_pathConnected (M:=S) (𝓡 2)
  exact (LocalOne.vanishing_iff _ _ (LocalOne.marking_base s)).mpr
    (vanish S o s g hg genus ρ hinj)

end Sum
end SurfaceConcordance
