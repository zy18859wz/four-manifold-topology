import IXSurfaceSlitAtlas
import IXSurfaceSlitPaste
import IXOrdinarySurface

/-! The closed slit of each actual comparison polygon is a compact
connected oriented topological surface with exactly one boundary circle. -/
noncomputable section
open Function Set Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas
open PhaseVIII PhaseIX PhaseIX.Bordered Rim Rim.History SpanningArc Seed Seed.ProductMarking Seed.PageBoundary SurfaceBanks
open private Reflection.coordinate from IXSurfaceModelReversal
open private SurfaceBanks.component from VIIIBoundaryClassification
open private Relative.endTime from VIIIRelativeSurface

theorem distinct (r : ℕ) (J : Ribbon (perimeter (2*r+1))) (d:DistinctEnds J) :
    Matching.Distinct J (Reflection.bankParam r).symm := by
  let A:=(VerticalAnnuli.boundary (2*r+1) (by omega)).trans (PerimeterArcs.sideEquiv _)
  let E:=Reflection.bankParam r
  have readPoint (b:Bool) (x:CircuitIndex.Color (2*r+1)×BoundaryCircles.Clock)
      (atEnd:J.chart (Relative.endTime b,0)=point r x) :
      SurfaceBanks.component r (Matching.label J E.symm b)=x.1:=by
    have z : Relative.trace J b 0=A x:=Subtype.ext atEnd
    have e : Reflection.coordinate r (E.symm (Relative.trace J b 0))=x :=
      A.injective ((E.apply_symm_apply _).trans z)
    exact congrArg Prod.fst e
  obtain ⟨x,y,ne,st,en⟩:=d
  intro eqn
  exact ne ((readPoint false x st).symm.trans ((congrArg (SurfaceBanks.component r) eqn).trans (readPoint true y en)))

attribute [local irreducible] PageRegion.roof
theorem ordinary (ori : FundamentalClassTheorem) (collars : PageRegion.JordanBicollars)
    (r : ℕ) (J : Ribbon (perimeter (2*r+1))) (d : DistinctEnds J) :
    Ordinary J.boundary ∧ Nonempty (J.boundary ≃ₜ Circle) := by
  let g:=2*r+1
  let : CompactSpace (Page g):=(ArcMarked.CutSurface.model_page r).1
  let : T2Space (Page g):=(ArcMarked.CutSurface.model_page r).2.1
  let : PathConnectedSpace (Page g):=(ArcMarked.CutSurface.model_page r).2.2.1
  let E:=(Reflection.bankParam r).symm
  have ne:=distinct r J d
  have pg : Ordinary (perimeter g):=by rw [←page_edge r];exact (Bordered.page ori collars r).ordinary
  let S:=closedSurface g (by dsimp [g];omega)
  let j : C(↥(perimeter g)ᶜ,S.carrier):=(PageRegion.roof g).comp ⟨Subtype.val,continuous_subtype_val⟩
  have ran : range j=interior (range (PageRegion.roof g)):=by
    ext u;constructor
    · rintro ⟨p,rfl⟩;exact (PageRegion.interior_iff r p.val).mpr p.property
    · intro hu;obtain ⟨p,rfl⟩:=interior_subset hu
      exact ⟨⟨p,(PageRegion.interior_iff r p).mp hu⟩,rfl⟩
  have ej : IsOpenEmbedding j:=⟨(PageRegion.roof_embedding g).comp IsEmbedding.subtypeVal,ran ▸ isOpen_interior⟩
  refine ⟨⟨inferInstance,inferInstance,Connectivity.cut_connected J E ne,plane J pg.plane,half J pg.half,?_⟩,
    Connectivity.boundary_circle J E ne⟩
  exact CoherentOrientation.of_open S (localization ori S) (j.comp (interiorMap J)) (ej.comp (interior_open J))

end EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas.distinct
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas.ordinary
