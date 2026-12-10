import EmbeddedSurfaces.Geometry.RimSlope
import EmbeddedSurfaces.Paper.DiskSurgery

/-! Nullity of a gluing slope from a disk filling at any radius. The
basepoint can move during the radial homotopy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence CategoryTheory
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
private theorem along {Y : Type} [TopologicalSpace Y] {f h : C(Circle,Y)}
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

theorem oldSlope_of_filling {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W]
    (a : C(Circle,W)) (h : C(W,OpenComplement F.parametrization)) (r : Set.Ioi (0:ℝ))
    (eqn : ∀ z, oldParallel c r z = h (a z)) : oldSlope c s = 1 := by
  let f := (oldTorus c s).comp ((ContinuousMap.id Circle).prodMk (.const Circle 1))
  have eqn₀ : f = oldParallel c ⟨s.d,s.hd⟩ := ContinuousMap.ext (torus_parallel c s)
  have eqn₁ : oldParallel c r = h.comp a := ContinuousMap.ext eqn
  let H : f.Homotopy (h.comp a) := eqn₀ ▸ eqn₁ ▸ slideParallel c ⟨s.d,s.hd⟩ r
  have t : onLoops f 1 (toLoop (.mk turn)) = 1 := by
    apply along H
    exact (onLoops_comp a h 1 _).trans ((congrArg (onLoops h (a 1)) (Subsingleton.elim _ 1)).trans (map_one _))
  apply toPathClass_injective
  rw [oldSlope_parallel]
  exact congrArg toPathClass t
end EmbeddedSurfaces.Geometry.Rim.Cutoff
