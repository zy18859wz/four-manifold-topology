import EmbeddedSurfaces.Geometry.SeedVerticalInitial
/-! The geometric sign retained by both first-vertical constructors. -/
noncomputable section
open ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed
open Rim RimIncidence
def DiskRoofPositive {g : ℕ} (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (ss : ∀ i, Cutoff (arcs i))
    (D : ProductTube (DiskHistory.preliminary p A arcs)) (q : surface g) : Prop :=
  ∃ (path : Path (DiskWhiskers.base p A arcs ss) ((D.unitSection (.const _ 1)) q))
    (χ : Loops _ ((D.unitSection (.const _ 1)) q) →* Zc),
      χ (Boundary.meridian D.boundary q)=.ofAdd 1 ∧
      ∀ i, χ ((RoofStep.rebase path).symm (SurfaceFactor.signedMeridian p A arcs ss i))=.ofAdd 1
end EmbeddedSurfaces.Geometry.Seed
