import IXClassification
import IXBankExtension
import VIIINativeCollars

/-! The simultaneous based bank comparison for the actual surgery site.
Only a single-boundary extension is needed before using the computed collars. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Rim Rim.History Rim.History.ArcMarked Rim.History.SpanningArc Seed Seed.ProductMarking
open Seed.BoundaryCircles Seed.PageBoundary Seed.FillTransport SurfaceBanks PhaseVIII
open private parametrization parametrization_apply read_bank degree_congr SurfaceBanks.negative
  SurfaceBanks.positive body_boundary model_boundary from VIIIBoundaryClassification

def BankMatch {S : ClosedOriented 2} (A : Site S) : Prop :=
  ∃ (r : ℕ) (e : compactCut A ≃ₜ Page (2*r+1)),
    (∀ b z, e (bankCircle A.cylinder A.cylinder_open A.cutoff.d b z)=model r b z) ∧
    (∀ x, e x ∈ perimeter (2*r+1) ↔ x.val ∈ AnnularCut.removed A.cylinder (A.cutoff.d+1)) ∧
    ∃ Q : C(Page (2*r+1),Circle), ∀ b,(Q.comp (model r b)).Homotopic (.id Circle)

theorem banks {g : ℕ} (hg : 0<g) (trans : SurfaceGenerators.ImageTransitive (closedSurface g hg))
    (classify : Classification) (one : OneBoundaryExtension) (ori : FundamentalClassTheorem)
    (collars : PageRegion.JordanBicollars) (A : Site (closedSurface g hg))
    (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ) : BankMatch A := by
  let j:=A.cylinder
  let d:=A.cutoff.d
  have emb:=A.cylinder_open
  have hd:=A.cutoff.hd
  obtain ⟨r,e,mark⟩:=identify classify _ (physical _ A conn ori) (page ori collars)
  have raw (b : Bool) : range ((e.symm:C(_, _)).comp (model r b))=range (bankCircle j emb d b) := by
    rw [mark]
    exact congrArg Set.range (funext (fun z=>Subtype.ext (CutSurface.bank_value A b z)))
  let c:=bankCircle j emb d
  let a (b : Bool):=(e.symm:C(Page (2*r+1),AnnularCut.Compact.body j d)).comp (model r b)
  let u (b : Bool):=parametrization (a b) (c b) (e.symm.isEmbedding.comp (model_embedded r b))
    (bank_embedded j emb d b) (raw b)
  have ue (b : Bool) (z : Circle) : c b (u b z)=e.symm (model r b z):=parametrization_apply .. 
  obtain ⟨f,hf⟩:=readout hg trans (AnnularCut.core j) (emb.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))) conn.isConnected
  let Q: C(Page (2*r+1),Circle):=(f.restrict (AnnularCut.Compact.body j d)).comp (e.symm:C(Page (2*r+1),AnnularCut.Compact.body j d))
  have hom (b : Bool) : (Q.comp (model r b)).Homotopic (u b:C(Circle,Circle)) := by
    have eqn : ((f.restrict _).comp (c b)).comp (u b:C(_,_))=Q.comp (model r b) := by
      apply ContinuousMap.ext; intro z; exact congrArg (f.restrict _) (ue b z)
    rw [←eqn]
    have H := (read_bank j emb d f hf b).compContinuousMap (u b : C(Circle,Circle))
    rw [ContinuousMap.id_comp] at H
    exact ⟨H⟩
  have same := (degree_congr (hom false)).symm.trans ((model_degrees r Q).trans (degree_congr (hom true)))
  obtain ⟨f₀,h₀⟩:=reader_of_equal _ Q u hom same
  let := PerimeterArcs.page_t2 (2*r+1)
  let P:= (nativeCollars j emb d hd).transport e u (fun b z=>(congrArg e (ue b z)).trans (e.apply_symm_apply _))
  obtain ⟨φ,hφ⟩:=correct_second _ (page ori collars r) one P (model_degrees r) f₀ h₀ u same
  let E:=e.trans φ
  have along (b : Bool) (z : Circle) : E (c b z)=model r b z := by
    obtain ⟨w,rfl⟩:=(u b).surjective z
    change φ (e (c b (u b w)))=_
    rw [ue,Homeomorph.apply_symm_apply,hφ]
  refine ⟨r,E,along,?_,f₀,h₀⟩
  intro p
  rw [model_boundary,←body_boundary j emb d hd]
  constructor
  · rintro ⟨b,z,h⟩; exact ⟨b,z,E.injective ((along b z).trans h)⟩
  · rintro ⟨b,z,rfl⟩; exact ⟨b,z,(along b z).symm⟩

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.banks
