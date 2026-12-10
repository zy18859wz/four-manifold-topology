import EmbeddedSurfaces.Geometry.SeedTubeMark
import EmbeddedSurfaces.Geometry.RimSlope
import EmbeddedSurfaces.Paper.DiskSurgery
/-! Applying the disk reduction to the actual equatorial seed, for a rim block
whose parallel at one radius lies in the upper chart. The homotopy between
radii uses the basing track of the rim coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed
open OAI.AlgebraicTopology.VanKampen RimIncidence CategoryTheory
open scoped ContDiff Manifold
variable (g : ℕ) (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

def orientedSurface : ClosedOriented 2 where
  carrier := surface g
  orientation := o

/-- Only the integral orientations are supplied; the surface, atlas,
embedding and compactness are those of the polynomial model. -/
def embedded : SurfaceIn (roundSphere 4 (by decide) v) where
  surface := orientedSurface g o
  parametrization := roundMap p L g
  embedded := round_embedding p L g

namespace DiskBlock
variable {g o v p L} (c : Rim.Coordinates (embedded g o v p L)) {k : Rim.LongArc} (s : Rim.Cutoff k)

private theorem trivialAlong {Y : Type} [TopologicalSpace Y] {f h : C(Circle,Y)}
    (H : f.Homotopy h) (x : Loops Circle 1) (hx : onLoops h 1 x = 1) : onLoops f 1 x = 1 := by
  let E := (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)).app (FundamentalGroupoid.mk 1)
  let e : Loops _ (f 1) ≃* Loops _ (h 1) := E.conj.op
  have nt : e (onLoops f 1 x) = onLoops h 1 x := by
    apply MulOpposite.unop_injective
    apply End.ext
    change E.inv ≫ (FundamentalGroupoid.map f).map (toPathClass x) ≫ E.hom = _
    rw [Iso.inv_comp_eq]
    exact (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass x)
  exact e.injective (nt.trans (hx.trans e.map_one.symm))

abbrev upperMap := (Complement.toRound g p L).comp (into (Equatorial.upper (Complement.function g)))

/-- The gluing slope vanishes if, at one radius, the parallel of the actual
block factors through the upper piece of the complement. -/
theorem slope_of_upper (r : Set.Ioi (0:ℝ)) (a : C(Circle,Equatorial.upper (Complement.function g)))
    (eqn : ∀ z, Rim.Cutoff.oldParallel c r z = upperMap.comp a z) : Rim.Cutoff.oldSlope c s = 1 := by
  let f := (Rim.Cutoff.oldTorus c s).comp ((ContinuousMap.id Circle).prodMk (.const Circle 1))
  have eqn₀ : f = Rim.Cutoff.oldParallel c ⟨s.d,s.hd⟩ := ContinuousMap.ext (Rim.Cutoff.torus_parallel c s)
  have eqn₁ : Rim.Cutoff.oldParallel c r = upperMap.comp a := ContinuousMap.ext eqn
  let H : f.Homotopy (upperMap.comp a) := eqn₀ ▸ eqn₁ ▸ Rim.Cutoff.slideParallel c ⟨s.d,s.hd⟩ r
  have trivialLoop : onLoops f 1 (toLoop (.mk Rim.Cutoff.turn)) = 1 := by
    apply trivialAlong H
    exact (onLoops_comp a upperMap 1 _).trans ((congrArg (onLoops upperMap (a 1)) (Subsingleton.elim _ 1)).trans (map_one _))
  apply toPathClass_injective
  rw [Rim.Cutoff.oldSlope_parallel]
  exact congrArg toPathClass trivialLoop

/-- On such a block, actual untwisted replacement has the one-meridian
amalgamated complement presentation, independently of the gluing radius. -/
def group_of_upper (r : Set.Ioi (0:ℝ)) (a : C(Circle,Equatorial.upper (Complement.function g)))
    (eqn : ∀ z, Rim.Cutoff.oldParallel c r z = upperMap.comp a z) :=
  Rim.Cutoff.diskGroup c s (slope_of_upper c s r a eqn)

end DiskBlock
end EmbeddedSurfaces.Geometry.Seed
