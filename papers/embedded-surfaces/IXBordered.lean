import IXLocalOrientation
import IXSurfacePageCharts
import VIIISurfaceInputs
import EmbeddedSurfaces.Geometry.SeedEvenFirstPrimitive

/-! An ordinary compact orientable two-boundary surface, recognized by
plane and half-plane charts and a coherent local integral orientation.
Both the physical cut and the comparison polygon satisfy these tests. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Seed Seed.ProductMarking Seed.PageBoundary Rim Rim.History Rim.History.ArcMarked
open SurfaceBanks PhaseVIII

variable {X : Type} [TopologicalSpace X]
def edge (p : Bool → C(Circle,X)) : Set X := range (p false) ∪ range (p true)
abbrev Inside (p : Bool → C(Circle,X)) := ↥(edge p)ᶜ

structure Surface (p : Bool → C(Circle,X)) : Prop where
  compact : CompactSpace X
  hausdorff : T2Space X
  connected : PathConnectedSpace X
  embedded : ∀ b, IsEmbedding (p b)
  disjoint : Disjoint (range (p false)) (range (p true))
  plane : ∀ x : Inside p, ∃ c : OpenPartialHomeomorph X (Euclid 2), x.val ∈ c.source
  half : ∀ b z, ∃ c : OpenPartialHomeomorph X (Euclid 1 × CutSurface.Ray),
      p b z ∈ c.source ∧ (c (p b z)).2.val=0
  orientable : CoherentOrientation.Orientable 2 (Inside p)

open private body_boundary model_boundary from VIIIBoundaryClassification

private theorem bank_interior {S : ClosedOriented 2} (A : Site S) (x : compactCut A) :
    x ∉ edge (CutSurface.bankCircle A) ↔ x.val∈interior (compactCut A) := by
  rw [CutSurface.interior_eq]
  have eqn (b : Bool) : CutSurface.bankCircle A b=bankCircle A.cylinder A.cylinder_open A.cutoff.d b := by
    ext z : 1
    exact Subtype.ext (CutSurface.bank_value A b z)
  rw [show CutSurface.bankCircle A=bankCircle A.cylinder A.cylinder_open A.cutoff.d from funext eqn]
  change (x∉edge _) ↔ x.val ∉ AnnularCut.removed A.cylinder (A.cutoff.d+1)
  apply not_congr
  rw [←body_boundary A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd x]
  constructor
  · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  · rintro ⟨b,h⟩; cases b; exact Or.inl h; exact Or.inr h

private theorem local_from_region {S : ClosedOriented 2} (f : C(X,S.carrier))
    (emb : IsEmbedding f) (p : Bool→C(Circle,X)) (reg : ∀ x, x∉edge p ↔ f x∈interior (range f))
    (ori : FundamentalClassTheorem) :
    (∀ x : Inside p, ∃ c : OpenPartialHomeomorph X (Euclid 2), x.val∈c.source) ∧
    CoherentOrientation.Orientable 2 (Inside p) := by
  let j : C(Inside p,S.carrier) := f.comp ⟨Subtype.val,continuous_subtype_val⟩
  have im : range j=interior (range f) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact (reg x.val).mp x.property
    · intro h; obtain ⟨x,rfl⟩:=interior_subset h
      exact ⟨⟨x,(reg x).mpr h⟩,rfl⟩
  have hj : IsOpenEmbedding j := ⟨emb.comp IsEmbedding.subtypeVal,im ▸ isOpen_interior⟩
  have op : IsOpen (edge p)ᶜ := by
    have eqn : (edge p)ᶜ = f ⁻¹' interior (range f) := ext reg
    rw [eqn]; exact isOpen_interior.preimage f.continuous
  refine ⟨?_,CoherentOrientation.of_open S (localization ori S) j hj⟩
  intro x
  let : Nonempty (Inside p):=⟨x⟩
  let a := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑) : Inside p→X)
  let b := hj.toOpenPartialHomeomorph j
  refine ⟨a.symm.trans (b.trans (chartAt (Euclid 2) (j x))),?_⟩
  have ha : x∈a.source := mem_univ _
  refine ⟨a.map_source ha,?_⟩
  change a.symm (a x) ∈ (b.trans (chartAt (Euclid 2) (j x))).source
  rw [a.left_inv ha]; exact ⟨mem_univ _,mem_chart_source ..⟩

theorem physical (S : ClosedOriented 2) (A : Site S)
    (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ) (ori : FundamentalClassTheorem) :
    Surface (CutSurface.bankCircle A) := by
  let f : C(compactCut A,S.carrier) := ⟨Subtype.val,continuous_subtype_val⟩
  have reg (x : compactCut A) : x∉edge (CutSurface.bankCircle A) ↔ f x∈interior (range f) := by
    change _ ↔ x.val ∈ interior (range ((↑):compactCut A→S.carrier))
    rw [Subtype.range_coe]; exact bank_interior A x
  have loc := local_from_region (S:=S) f IsEmbedding.subtypeVal _ reg ori
  refine ⟨(CutSurface.compact_hausdorff A).1,(CutSurface.compact_hausdorff A).2,
    CutSurface.connected A conn,CutSurface.bank_embedded A,CutSurface.banks_disjoint A,loc.1,?_,loc.2⟩
  intro b z
  obtain ⟨c,inside,val⟩:=CutSurface.boundary_chart A b z
  exact ⟨c,inside,congrArg (fun a : Euclid 1 × CutSurface.Ray=>a.2.val) val⟩

theorem page_edge (r : ℕ) : edge (model r)=perimeter (2*r+1) := by
  ext x; rw [model_boundary]
  constructor
  · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  · rintro ⟨b,h⟩; cases b; exact Or.inl h; exact Or.inr h

attribute [local irreducible] PageRegion.roof SurfaceBanks.model
theorem page_test (r : ℕ) (x : Page (2*r+1)) :
    x∉edge (model r) ↔ PageRegion.roof (2*r+1) x ∈ interior (range (PageRegion.roof (2*r+1))) := by
  calc
    _ ↔ x ∉ perimeter (2*r+1) := not_congr (Set.ext_iff.mp (page_edge r) x)
    _ ↔ _ := (PageRegion.interior_iff r x).symm

theorem page (ori : FundamentalClassTheorem) (collars : PageRegion.JordanBicollars) (r : ℕ) :
    Surface (model r) := by
  let g := 2*r+1
  let S := closedSurface g (by dsimp [g];omega)
  let f := PageRegion.roof g
  have loc := local_from_region (S:=S) f (PageRegion.roof_embedding g) (model r) (page_test r) ori
  have old:=CutSurface.model_page r
  refine ⟨old.1,old.2.1,old.2.2.1,model_embedded r,?_,loc.1,PageRegion.boundary_chart collars r,loc.2⟩
  apply disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨w,e⟩
  let P:=SurfaceSlit.Reflection.bankParam r
  have q : P (true,w)=P (false,z) := Subtype.ext ((SurfaceSlit.Reflection.bankParam_val r true w).trans
    (e.trans (SurfaceSlit.Reflection.bankParam_val r false z).symm))
  exact (by decide : true ≠ false) (congrArg Prod.fst (P.injective q))
end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.physical
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.page
