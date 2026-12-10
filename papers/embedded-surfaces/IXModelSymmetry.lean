import IXArcPlacement

/-! Simultaneously reverse both marked boundary circles of every odd polygon
page, including the genus-zero annulus, using a single unoriented regular
neighborhood of the explicit spanning arc and one-boundary extension. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Rim Rim.History ArcMarked Seed Seed.ProductMarking Seed.PageBoundary
open SurfaceBanks SurfaceSlit PhaseVIII
open private bank_perim marked_ends from IXArcPlacement
open private SurfaceBanks.negative SurfaceBanks.positive from VIIIBoundaryClassification
open private Relative.endTime from VIIIRelativeSurface
open private Reflection.framed from IXSurfaceModelReversal
open private Characters.improve from IXSlitGenus
attribute [local irreducible] ProductMarking.actual PageBoundary.south OddAccess.q₂ OddAccess.beta

/-- The compact polygon page admits a self-homeomorphism preserving the
two banks individually and inducing degree minus one on both. -/
theorem model_symmetry (ori : FundamentalClassTheorem) (circles : PageRegion.JordanBicollars)
    (neighborhood : ProperArcNeighborhoods) (boundary : BoundaryTheorem) : ModelReversal := by
  intro r
  let g:=2*r+1
  let p:=model r
  let D:=perimeter g
  let :=PerimeterArcs.page_t2 g
  have ordinary : Ordinary D := by
    change Ordinary (perimeter (2*r+1))
    rw [←page_edge r]; exact (page ori circles r).ordinary
  have hx : p false 1=(OddAccess.q₂ r).val :=
    (congrArg (p false) Cutoff.turn.source.symm).trans ((SurfaceBanks.negative r 0).trans (OddBoundaryWord.lap r).source)
  have hy : p true 1=south g :=
    (congrArg (p true) Cutoff.turn.source.symm).trans ((SurfaceBanks.positive r 0).trans (mainLap r).source)
  let a : Path (p false 1) (p true 1) := (OddAccess.beta r).symm.cast hx hy
  have ea : IsEmbedding a :=
    (((OddAccess.beta r).continuous.isClosedEmbedding (OddAccess.injective r)).isEmbedding).comp unitInterval.symmHomeomorph.isEmbedding
  have ends (t : I) : a t∈D ↔ t=0 ∨ t=1 := by
    constructor
    · intro h
      by_contra! bad
      apply OddAccess.interior_avoids r (unitInterval.symm t) _ h
      have lo := lt_of_le_of_ne t.2.1 (fun e=>bad.1 (Subtype.ext e.symm))
      have hi := lt_of_le_of_ne t.2.2 (fun e=>bad.2 (Subtype.ext e))
      change 0<1-(t:ℝ) ∧ 1-(t:ℝ)<1
      constructor <;> linarith
    · rintro (rfl|rfl)
      · exact a.source.symm ▸ bank_perim r false 1
      · exact a.target.symm ▸ bank_perim r true 1
  obtain ⟨J,j⟩:=parametrize neighborhood ordinary a.toContinuousMap ea ends
  have anchored : Arc.Anchored J := by
    intro b; cases b; exact (j 0).trans a.source; exact (j 1).trans a.target
  obtain ⟨cut,⟨circle⟩⟩:=Atlas.ordinary ori circles r J (marked_ends J anchored)
  apply Reflection.framed r J ⟨1,anchored false⟩ ⟨1,anchored true⟩
  intro f
  exact Characters.improve boundary cut circle (Homeomorph.refl _) (by simp) f

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.model_symmetry
