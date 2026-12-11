import SurfaceConcordance.EightJSJWedge

/-! Which parts of the disk boundary lift to the two gluing surfaces.
The second orbit arc includes the extra rectangle corners. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem unglued_rest {r : I} (h : r ∉ range adjust) (x : Cycle) : big (r,x) ∈ restA := by
  intro e
  obtain ⟨⟨s,y⟩,k⟩ := interior_subset e
  exact h ⟨s,congrArg Prod.fst (big_inj ((adjust_eq s y).trans k))⟩

theorem roof_mem (r : I) (x : Cycle) : plusMap (big (r,x)) ∈ wedge := by
  by_cases h : r ∈ range adjust
  · obtain ⟨t,rfl⟩ := h
    rw [adjust_eq,plus_band]
    exact .inr ⟨_,rfl⟩
  · rw [plus_rest _ (unglued_rest h x)]
    exact .inl ⟨((r,x),1),rfl⟩

def roof : C(Ann,↥wedge) :=
  ⟨fun z => ⟨plusMap (big z),roof_mem _ _⟩,(plusMap.continuous.comp big.continuous).subtype_mk _⟩

theorem roof_bay (s : I) (x : Cycle) :
    roof (adjust s,x) = inner (torus (backArc s,x)) := by
  apply Subtype.ext
  change plusMap (big (adjust s,x)) = _
  rw [adjust_eq,plus_band]
  rfl

theorem roof_rect {r : I} (h : r ∉ range adjust) (x : Cycle) :
    roof (r,x) = port ((r,x),1) :=
  Subtype.ext (plus_rest _ (unglued_rest h x))

theorem roof_act (r : I) (x a : Cycle) :
    longitudinalSpin.act (a,roof (r,x)) = roof (r,x+a) := by
  by_cases h : r ∈ range adjust
  · obtain ⟨s,rfl⟩ := h
    rw [roof_bay,roof_bay,acts_inner]
    rfl
  · rw [roof_rect h,roof_rect h,acts_port]
    rfl

def floorArc : C(I,HalfBase) :=
  rectangle.comp ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
def roofArc : C(I,HalfBase) :=
  longitudinalSpin.π.comp (roof.comp ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩)

theorem floor_emb : IsClosedEmbedding floorArc :=
  floorArc.continuous.isClosedEmbedding fun _ _ e => congrArg Prod.fst (rectangle_emb.injective e)

theorem roof_rep (r : I) (x : Cycle) :
    roofArc r = longitudinalSpin.π (roof (r,x)) := by
  refine (longitudinalSpin.orbits (roof (r,0)) _).mpr ⟨x,?_⟩
  rw [roof_act,zero_add]

theorem roof_emb : IsClosedEmbedding roofArc := by
  apply roofArc.continuous.isClosedEmbedding
  intro r t e
  obtain ⟨a,h⟩ := (longitudinalSpin.orbits (roof (r,0)) (roof (t,0))).mp e
  rw [roof_act] at h
  have k := big_inj (plus_inj (congrArg Subtype.val h))
  exact congrArg Prod.fst k

theorem arcs_apart : Disjoint (range floorArc) (range roofArc) := by
  apply disjoint_left.mpr
  rintro _ ⟨r,rfl⟩ ⟨s,h⟩
  obtain ⟨a,e⟩ := (longitudinalSpin.orbits (roof (s,0)) (port ((r,0),0))).mp h
  rw [roof_act] at e
  exact disjoint_left.mp levels_disjoint (mem_range_self (big (r,0)))
    ⟨big (s,0+a),congrArg Subtype.val e⟩

theorem half_marked : ∃ B : Set HalfBase,DiskPair HalfBase B ∧
    range floorArc ⊆ B ∧ range roofArc ⊆ B := by
  obtain ⟨D,hD,_,rect,side⟩ := half_disk
  refine ⟨D,hD,?_,?_⟩
  · rintro _ ⟨r,rfl⟩
    exact rect ⟨⟨(r,0),.inr (.inr (.inl rfl)),rfl⟩,floor_no r⟩
  · rintro _ ⟨r,rfl⟩
    rw [roof_rep r 0]
    by_cases h : r ∈ range adjust
    · obtain ⟨s,rfl⟩ := h
      rw [roof_bay,← bay_rep]
      exact side s
    · rw [roof_rect h,← rectangle_rep]
      apply rect
      refine ⟨⟨(r,1),.inr (.inr (.inr rfl)),rfl⟩,?_⟩
      rintro ⟨v,e⟩
      obtain ⟨s,k,_⟩ := (half_cross _ _).mp e.symm
      exact h ⟨s,congrArg Prod.fst k⟩

theorem edge_to_arc (p : ↥wedge) (hp : p.val ∈ edge) :
    longitudinalSpin.π p ∈ range floorArc ∨ longitudinalSpin.π p ∈ range roofArc := by
  change p.val ∈ minus ∪ plus at hp
  rw [← minus_eq,← plus_eq] at hp
  rcases hp with ⟨s,e⟩|⟨s,e⟩
  · obtain ⟨⟨r,x⟩,rfl⟩ := (window_iff s 0).mp (show levelMap 0 s ∈ wedge from e.symm ▸ p.property)
    exact .inl ⟨r,(rectangle_rep r 0 x).trans (congrArg longitudinalSpin.π (Subtype.ext e))⟩
  · have inside : s ∈ range big := by
      by_cases h : s ∈ range annular
      · obtain ⟨z,rfl⟩ := h
        exact interior_subset (small_inside z)
      · have hR : s ∈ restA := fun l => h (interior_subset l)
        rw [plus_rest _ hR] at e
        exact (window_iff s 1).mp (show levelMap 1 s ∈ wedge from e.symm ▸ p.property)
    obtain ⟨⟨r,x⟩,rfl⟩ := inside
    exact .inr ⟨r,(roof_rep r x).trans (congrArg longitudinalSpin.π (Subtype.ext e))⟩

end SurfaceConcordance.GraphBuild.Cut
