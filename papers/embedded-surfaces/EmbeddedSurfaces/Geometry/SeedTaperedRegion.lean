import EmbeddedSurfaces.Geometry.SeedPlanar
noncomputable section
open Set
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
abbrev Axis (g : ℕ) := ↥(Icc (-(radius g)) (radius g))
def taper (g : ℕ) (x : ℝ) := min 1 (radius g-|x|)
def polyBody (g : ℕ) (A B : C(Axis g,ℝ)) : Set (Axis g × Plane) :=
  {p | |p.2.1| ≤ taper g p.1 ∧ |p.2.2| ≤ taper g p.1 - |p.2.1| +
    max 0 p.2.1 * A p.1 + max 0 (-p.2.1) * B p.1}
end EmbeddedSurfaces.Geometry.Seed.CutBall
