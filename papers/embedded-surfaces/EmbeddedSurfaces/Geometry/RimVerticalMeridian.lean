import EmbeddedSurfaces.Geometry.RimIteratedMarking
import EmbeddedSurfaces.Geometry.RimBlockFromTube
import EmbeddedSurfaces.Topology.BoundaryNaturality

/-! The signed old torus meridian in a rim block made from a product tube,
including its actual common basing path. -/
noncomputable section
open Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
open NormalUpdate RimIncidence RoofStep Cutoff

/-- Transport along the constant unit section identifies oriented tube fibers at the
two endpoints, with the specified path and without conjugating the answer. -/
theorem fiber_transport {S E : Type} [TopologicalSpace S] [TopologicalSpace E]
    (j : C(S × Circle,E)) {x y : S} (p : Path x y) :
    rebase (p.map (j.continuous.comp (continuous_id.prodMk continuous_const)))
      (Boundary.meridian j y) = Boundary.meridian j x := by
  let H : (j.comp (Boundary.fiber x)).Homotopy (j.comp (Boundary.fiber y)) :=
    { toFun := fun u => j (p u.1,u.2)
      continuous_toFun := j.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z => by simp [Boundary.fiber]
      map_one_left := fun z => by simp [Boundary.fiber] }
  let w := (winding (1:Circle)).symm (.ofAdd 1)
  have eqn := Based.homotopy H (1:Circle) (.mk (H.evalAt 1)) w
  simp only [Path.Homotopic.Quotient.trans_symm,Based.based_refl] at eqn
  exact eqn.symm

private theorem same_circle {E : Type} [TopologicalSpace E] {q : E}
    (f g : C(Circle,E)) (p : Path q (f 1)) (b : Path q (g 1))
    (hp : ∀ t, p t = b t) (hc : ∀ z, f z = g z) :
    rebase p (meridian f 1) = rebase b (meridian g 1) := by
  obtain rfl : f=g := ContinuousMap.ext hc
  obtain rfl : p=b := Path.ext (funext hp)
  rfl

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc}
    (s : Cutoff k) (D : ProductTube F.parametrization) (h : Aligned c s D)
    {q : F.surface.carrier} (θ : Circle) (a : Path q (entry c s θ))

/-- The actual van Kampen torus meridian, in the based marking used in the
two-stage calculation, is the positive normal fiber at the surface basepoint. -/
theorem oldMark_meridian :
    oldMark c s D h θ a (oldMeridian c s) = Boundary.meridian D.boundary q := by
  rw [←DisjointMeridian.oldCircle_signed]
  refine (same_circle (DisjointMeridian.oldCircle c s)
    (D.boundary.comp (Boundary.fiber (annulusSource c (1,0)))) _ _
    (reference_agrees c s D h θ a) (fun z => ?_)).trans
    (fiber_transport D.boundary (sourceReference c s θ a))
  exact Subtype.ext (h 1 0 z (by simp; linarith [s.hd]) (by simp)).symm

/-- In the canonically constructed smooth block, alignment follows from the
coordinates. Only a sign choice for the single tube fiber is needed. -/
theorem tubeBlock_positive
    (A : PartialDiffeomorph (𝓡 2) annulusModel F.surface.carrier Annulus ∞)
    (onto : A.target=univ)
    (forward : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
    (backward : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
    (χ : Loops _ (D.unitSection (ContinuousMap.const _ 1) q) →* Zc)
    (positive : χ (Boundary.meridian D.boundary q)=.ofAdd 1)
    (b : Path q (entry (TubeBlock.coordinates A onto D forward backward s) s θ)) :
    χ (oldMark _ s D (TubeBlock.aligned A onto D forward backward s) θ b
      (oldMeridian (TubeBlock.coordinates A onto D forward backward s) s)) = .ofAdd 1 := by
  rw [oldMark_meridian,positive]

end EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.fiber_transport
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.oldMark_meridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.tubeBlock_positive
