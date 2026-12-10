import EmbeddedSurfaces.Geometry.RimBothFactors
import EmbeddedSurfaces.Geometry.RimSlope

/-! In the common presentation the second torus generator is the push
of the actual based annulus core, with the source access path exhibited
before any comparison with the preferred perimeter of a page. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open RimIncidence Cutoff RoofStep
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube F.parametrization) (h : Aligned c s D)
variable {q : F.surface.carrier} (θ : Circle) (a : Path q (entry c s θ))

/-- In the source surface follow the same approach, traverse the annulus
core once in increasing circle parameter, and return on the same path. -/
def sourceSlope : Loops F.surface.carrier q :=
  let circle := (annulusSource c).comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ (0:ℝ)))
  rebase (sourceReference c s θ a) (toLoop (.mk (turn.map circle.continuous)))

private theorem based_traces {Y : Type*} [TopologicalSpace Y] {x y z : Y} (p : Path x y) (q : Path x z)
    (l : Path y y) (k : Path z z) (path : ∀ u, p u=q u) (core : ∀ u, l u=k u) :
    rebase p (toLoop (.mk l)) = rebase q (toLoop (.mk k)) := by
  obtain rfl : y=z := p.target.symm.trans ((path 1).trans q.target)
  obtain rfl : p=q := Path.ext (funext path)
  obtain rfl : l=k := Path.ext (funext core)
  rfl

/-- Exact equality in the old exterior with the same basing used for the
conjugating longitude in the new exterior. -/
theorem pushes_slope :
    rebase ((referencePath c s D h θ a).map (outsideIntoOld c s).continuous) (oldSlope c s) =
      onLoops (D.unitSection (ContinuousMap.const _ 1)) q (sourceSlope c s θ a) := by
  let S := D.unitSection (ContinuousMap.const _ 1)
  let v := (oldTorus c s).comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ 1))
  let u := (annulusSource c).comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ (0:ℝ)))
  have eqn : oldSlope c s = toLoop (.mk (turn.map v.continuous)) := by
    apply toPathClass_injective
    exact (oldSlope_parallel c s).trans (toPathClass_toLoop _).symm
  rw [eqn,sourceSlope,rebase_naturality]
  apply based_traces _ _ (turn.map v.continuous) ((turn.map u.continuous).map S.continuous)
  · exact reference_agrees c s D h θ a
  · intro t
    apply Subtype.ext
    exact (h (turn t) 0 1 (by simp; linarith [s.hd]) (by simp)).symm
end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.pushes_slope
