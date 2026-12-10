import FramedSeedGroups
import PresentedClassicalHorizontal
import EmbeddedSurfaces.Geometry.RimKnotPresentation

/-! Surface seeds for framed presentations of classical knots. The only
group-theoretic hypothesis on a presented closed knot is the conventional
incompressibility of its peripheral torus in its complement. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds
open Rim RimIncidence KnotAbelianization OrientedCap FramedSeedGroups ProductMarking PageBoundary LongitudeSubgroups DiskHistory Horizontal
attribute [local irreducible] ProductMarking.actual Horizontal.horizontalLoop Horizontal.base DiskWhiskers.base DiskHistory.preliminary
theorem all_genera {K : ClassicalKnot} (P : FramedPresentation K)
    (inc : IncompressiblePeriphery K) (g : ℕ) (hg : 0<g) : FaithfulSeed g :=
  all_positive_genera P.arc P.cutoff P.tube (P.infinite inc (preferred P.tube)) g hg

theorem even (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    {J : Fin (2*r) → ClassicalKnot} (P : ∀ i, FramedPresentation (J i))
    (inc : ∀ i, IncompressiblePeriphery (J i)) {K : ClassicalKnot} (V : FramedPresentation K)
    (incV : IncompressiblePeriphery K) : FaithfulSeed (2*r) :=
  FramedSeedGroups.even r hr p L (fun i => (P i).arc) (fun i => (P i).cutoff) (fun i => (P i).tube)
    (fun i => (P i).infinite (inc i) (preferred (P i).tube)) V.arc V.cutoff V.tube (V.infinite incV (preferred V.tube))

theorem odd (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    {J : Fin (2*r+1) → ClassicalKnot} (P : ∀ i, FramedPresentation (J i))
    (inc : ∀ i, IncompressiblePeriphery (J i)) {K N : ClassicalKnot} (V : FramedPresentation K) (B : FramedPresentation N)
    (incV : IncompressiblePeriphery K) (incB : IncompressiblePeriphery N) : FaithfulSeed (2*r+1) :=
  FramedSeedGroups.odd r p L (fun i => (P i).arc) (fun i => (P i).cutoff) (fun i => (P i).tube)
    (fun i => (P i).infinite (inc i) (preferred (P i).tube))
    V.arc V.cutoff V.tube (V.infinite incV (preferred V.tube)) B.arc B.cutoff B.tube (B.infinite incB (preferred B.tube))

end EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds
#print axioms EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds.all_genera
