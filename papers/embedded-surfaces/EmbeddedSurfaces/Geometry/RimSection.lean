import EmbeddedSurfaces.Geometry.RimSlope
import EmbeddedSurfaces.Topology.PushOff

/-! Character of the old incidence slope for a global section aligned with
the local coordinates along the surgery curve. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence ContinuousMap Set CategoryTheory

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)

def coreCurve : C(Circle,F.surface.carrier) :=
  ⟨fun z => c.annulus.invFun (z,0), (continuousOn_univ.mp
    (c.annulus_onto ▸ c.annulus.contMDiffOn_invFun.continuousOn)).comp (by fun_prop)⟩

private def nullWinding {Y : Type} [TopologicalSpace Y] (f : C(Circle,Y)) : Prop :=
  ∀ χ : Loops Y (f 1) →* Zc, χ (onLoops f 1 (toLoop (.mk turn))) = 1

private theorem null_of_homotopy {Y : Type} [TopologicalSpace Y] {f g : C(Circle,Y)}
    (H : f.Homotopy g) (hg : nullWinding g) : nullWinding f := by
  intro χ
  let E := (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)).app (FundamentalGroupoid.mk 1)
  let e : Loops Y (f 1) ≃* Loops Y (g 1) := E.conj.op
  have h : e (onLoops f 1 (toLoop (.mk turn))) = onLoops g 1 (toLoop (.mk turn)) := by
    apply MulOpposite.unop_injective
    apply End.ext
    let a : FundamentalGroupoid.mk (1:Circle) ⟶ FundamentalGroupoid.mk (1:Circle) := .mk turn
    change E.inv ≫ (FundamentalGroupoid.map f).map a ≫ E.hom = (FundamentalGroupoid.map g).map a
    rw [Iso.inv_comp_eq]
    exact (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality
      (show FundamentalGroupoid.mk (1:Circle) ⟶ FundamentalGroupoid.mk (1:Circle) from .mk turn)
  have eqn := hg (χ.comp e.symm.toMonoidHom)
  change χ (e.symm _) = 1 at eqn
  rwa [← h, e.symm_apply_apply] at eqn

variable {k : LongArc} (s : Cutoff k)

/-- An aligned constant section with derived push-off gives the zero
character of the literal gluing slope at its own, possibly different radius. -/
theorem oldSlope_character_of_section
    (ι : C(F.surface.carrier × PushOff.Circle, OpenComplement F.parametrization))
    (b : PushOff.Circle) (r : Ioi (0:ℝ))
    (aligned : ∀ z, ι (coreCurve c z,b) = oldParallel c r z)
    (derived : ((PushOff.pushOff ι (coreCurve c 1) b).op).range ≤ commutator _)
    (χ : OldGroup c s →* Zc) : χ (oldSlope c s) = 1 := by
  let sectionMap : C(Circle,OpenComplement F.parametrization) :=
    ι.comp ((coreCurve c).prodMk (.const Circle b))
  have hn : nullWinding sectionMap := by
    intro ψ
    apply Group.Abelianization.commutator_le_ker ψ
    apply derived
    exact ⟨onLoops (coreCurve c) 1 (toLoop (.mk turn)),rfl⟩
  have hsection : sectionMap = oldParallel c r := ContinuousMap.ext aligned
  rw [hsection] at hn
  let atTorus : C(Circle,OpenComplement F.parametrization) :=
    (oldTorus c s).comp ((ContinuousMap.id Circle).prodMk (.const Circle 1))
  have ht : atTorus = oldParallel c ⟨s.d,s.hd⟩ := ContinuousMap.ext (torus_parallel c s)
  have hz : nullWinding atTorus := ht ▸ null_of_homotopy (slideParallel c ⟨s.d,s.hd⟩ r) hn
  change χ (toLoop (toPathClass (oldSlope c s))) = 1
  rw [oldSlope_parallel]
  exact hz χ

end EmbeddedSurfaces.Geometry.Rim.Cutoff
