import IXSurfacePageBanks
import IXSurfaceRegionCollar

/-! Two-dimensional half-plane charts on the banks of the odd comparison
page. The ambient input is the ordinary two-sided collar theorem for a
Jordan circle in a closed oriented surface, with no prescribed parameter. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion
open Seed HeightBall ProductMarking PageBoundary SurfaceSlit.Reflection
open Rim.History.ArcMarked
local notation "G" r => (2*r+1)

/-- The ordinary two-sided Jordan collar, formulated without choices of
angular orientation or agreement between parametrizations. -/
def JordanBicollars : Prop :=
  ∀ (S : ClosedOriented 2) (f : C(Circle,S.carrier)),IsEmbedding f →
    ∃ j : C(Circle×ℝ,S.carrier),IsOpenEmbedding j ∧
      range (fun z : Circle=>j (z,0))=range f

private def bank (r : ℕ) (b : Bool):=(roof (G r)).comp (model r b)

private theorem apart (r : ℕ) (b : Bool) : Disjoint (range (bank r b)) (range (bank r (!b))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨w,eqn⟩
  have same : bankParam r (!b,w)=bankParam r (b,z):=Subtype.ext ((roof_embedding _).injective eqn)
  have h:=congrArg Prod.fst ((bankParam r).injective same)
  cases b <;> cases h

private theorem whole (r : ℕ) (b : Bool) :
    _root_.frontier (range (roof (G r)))=range (bank r b) ∪ range (bank r (!b)) := by
  rw [frontier]
  ext x; constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨⟨d,z⟩,eqn⟩:=(bankParam r).surjective ⟨q,hq⟩
    have e : model r d z=q:=congrArg Subtype.val eqn
    have which : d=b ∨ d= !b:=by cases b <;> cases d <;> decide
    rcases which with rfl|rfl
    · exact Or.inl ⟨z,congrArg (roof _) e⟩
    · exact Or.inr ⟨z,congrArg (roof _) e⟩
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨_,(bankParam r (b,z)).property,rfl⟩
    · exact ⟨_,(bankParam r (!b,z)).property,rfl⟩

private theorem from_bicollar (r : ℕ) (b : Bool)
    (j : C(Circle×ℝ,surface (G r))) (ej : IsOpenEmbedding j)
    (core : range (fun z : Circle=>j (z,0))=range (bank r b)) :
    ∃ h : C(Circle×CutSurface.Ray,Page (G r)),IsOpenEmbedding h ∧
      (range (fun z : Circle=>h (z,⟨0,show (0:ℝ)≤0 by norm_num⟩))=range (model r b)) := by
  let B:=range (roof (G r))
  have cl : IsClosed B := (isCompact_range (roof _).continuous).isClosed
  have op : IsOpen (range (bank r (!b)))ᶜ := (isCompact_range (bank r (!b)).continuous).isClosed.isOpen_compl
  have away (z : Circle) : j (z,0)∈(range (bank r (!b)))ᶜ := by
    apply disjoint_left.mp (apart r b)
    rw [←core]; exact mem_range_self z
  obtain ⟨k,ek,ke,off⟩:=RegionCollar.narrow j ej op away
  have img : range (fun z : Circle=>k (z,0))=range (bank r b):=(congrArg range (funext ke)).trans core
  have front (z : Circle) (t : ℝ) : k (z,t)∈_root_.frontier B ↔ t=0 := by
    rw [show _root_.frontier B=range (bank r b) ∪ range (bank r (!b)) from whole r b,
      mem_union,or_iff_left (off (z,t)),←img]
    constructor
    · rintro ⟨w,h⟩; exact (congrArg Prod.snd (ek.injective h)).symm
    · rintro rfl; exact mem_range_self z
  have core_mem : k (1,0)∈range (bank r b):=img ▸ mem_range_self (1:Circle)
  obtain ⟨q,hq⟩:=core_mem
  have thick : k (1,0)∈closure (interior B) := hq ▸ dense_interior r (model r b q)
  obtain ⟨c,ec,values⟩:=RegionCollar.half_collar k cl front ek thick
  let H:= (roof_embedding (G r)).toHomeomorph
  let h : C(Circle×CutSurface.Ray,Page (G r)) := (H.symm:C(B,Page (G r))).comp c
  refine ⟨h,H.symm.isOpenEmbedding.comp ec,?_⟩
  have effect (z : Circle) : roof (G r) (h (z,⟨0,show (0:ℝ)≤0 by norm_num⟩))=k (z,0):=
    (congrArg Subtype.val (H.apply_symm_apply _)).trans (values z)
  ext p; constructor
  · rintro ⟨z,rfl⟩
    have m : k (z,0)∈range (bank r b):=img ▸ mem_range_self z
    obtain ⟨u,eqn⟩:=m
    exact ⟨u,(roof_embedding _).injective (eqn.trans (effect z).symm)⟩
  · rintro ⟨z,rfl⟩
    have m : bank r b z∈range (fun z : Circle=>k (z,0)):=img.symm ▸ mem_range_self z
    obtain ⟨u,eu⟩:=m
    exact ⟨u,(roof_embedding _).injective ((effect u).trans eu)⟩

theorem boundary_chart (ordinary : JordanBicollars) (r : ℕ) (b : Bool) (z : Circle) :
    ∃ c : OpenPartialHomeomorph (Page (G r)) (Euclid 1 × CutSurface.Ray),
      model r b z∈c.source ∧ (c (model r b z)).2.val=0 := by
  obtain ⟨j,ej,core⟩:=ordinary (closedSurface (G r) (by omega)) (bank r b)
    ((roof_embedding _).comp (model_embedded ..))
  obtain ⟨h,eh,ran⟩:=from_bicollar r b j ej core
  have atp : model r b z∈range (fun w : Circle=>h (w,⟨0,show (0:ℝ)≤0 by norm_num⟩)):=ran.symm ▸ mem_range_self z
  obtain ⟨w,eqn⟩:=atp
  let zero : CutSurface.Ray:=⟨0,show (0:ℝ)≤0 by norm_num⟩
  let _ : Nonempty (Circle×CutSurface.Ray):=⟨(w,zero)⟩
  let e:=eh.toOpenPartialHomeomorph h
  let f:=(chartAt (Euclid 1) w).prod (OpenPartialHomeomorph.refl CutSurface.Ray)
  have he : (w,zero)∈e.source:=mem_univ _
  have bound : model r b z=e (w,zero):=eqn.symm
  have mark : e.symm (model r b z)=(w,zero):=bound ▸ e.left_inv he
  refine ⟨e.symm.trans f,⟨bound ▸ e.map_source he,?_⟩,?_⟩
  · change e.symm (model r b z) ∈f.source; rw [mark]
    exact ⟨mem_chart_source ..,mem_univ _⟩
  · change (f (e.symm (model r b z))).2.val=0; rw [mark]; rfl

end EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion.boundary_chart
