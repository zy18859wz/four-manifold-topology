import FramedSeedGroups
import EmbeddedSurfaces.Geometry.RimAmbientPresentation

/-! The seed depends only on identifying the compactified framed knot
with the given knot type by a homeomorphism of ambient pairs. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds
open Rim FramedSeedGroups
/-- Uniform choice of the same classical knot at all operations. The
homeomorphism witnesses the ordinary knot type; the surgery section and
the sign of its own geometric fiber are produced by the construction. -/
theorem all_genera_ambient {K : ClassicalKnot} (P : AmbientPresentation K)
    (inc : OrientedCap.IncompressiblePeriphery K) (g : ℕ) (hg : 0 < g) : FaithfulSeed g :=
  all_positive_genera P.arc P.cutoff P.tube (P.infinite inc (KnotAbelianization.preferred P.tube)) g hg
end EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds
#print axioms EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds.all_genera_ambient
