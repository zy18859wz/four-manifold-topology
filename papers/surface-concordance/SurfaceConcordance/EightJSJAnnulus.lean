import SurfaceConcordance.EightJSJRoof

/-! Both halves have one disk as orbit space. Their identified set
is exactly the two disjoint arcs, with the same parametrization. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def diskIn (i : Bool) : C(HalfBase,innerSpin.Base) :=
  longitudinalSpin.induced innerSpin (copy i) (spin_copy i)

theorem diskIn_emb (i : Bool) : IsClosedEmbedding (diskIn i) :=
  (diskIn i).continuous.isClosedEmbedding
    (longitudinalSpin.induced_inj innerSpin (copy i) (spin_copy i) (copy_inj i))

theorem base_cover (x : innerSpin.Base) : x ∈ range (diskIn false) ∨ x ∈ range (diskIn true) := by
  obtain ⟨p,rfl⟩ := innerSpin.onto x
  obtain ⟨i,y,rfl⟩ := copy_exhaust p
  cases i
  · exact .inl ⟨longitudinalSpin.π y,rfl⟩
  · exact .inr ⟨longitudinalSpin.π y,rfl⟩

theorem base_cross (x y : HalfBase) :
    diskIn false x = diskIn true y ↔ x = y ∧ (x ∈ range floorArc ∨ x ∈ range roofArc) := by
  constructor
  · obtain ⟨p,rfl⟩ := longitudinalSpin.onto x
    obtain ⟨q,rfl⟩ := longitudinalSpin.onto y
    intro e
    obtain ⟨a,h⟩ := (innerSpin.orbits (copy false p) (copy true q)).mp e
    rw [spin_copy] at h
    obtain ⟨z,u,v⟩ := (duplicate.cross (longitudinalSpin.act (a,p)).val q.val).mp
      (congrArg Subtype.val h)
    change z.val = (longitudinalSpin.act (a,p)).val at u
    change z.val = q.val at v
    have same := (longitudinalSpin.orbits p q).mpr ⟨a,Subtype.ext (u.symm.trans v)⟩
    exact ⟨same,same.symm ▸ edge_to_arc q (v ▸ z.property)⟩
  · rintro ⟨rfl,(⟨t,rfl⟩|⟨t,rfl⟩)⟩
    · let p := port ((t,0),0)
      have edgep : p.val ∈ edge := .inl ⟨(big (t,0),0),⟨mem_univ _,rfl⟩,rfl⟩
      exact congrArg innerSpin.π (show first p = second p from
        Subtype.ext (duplicate.joined ⟨_,edgep⟩))
    · let p := roof (t,0)
      have edgep : p.val ∈ edge := .inr (by rw [← plus_eq]; exact mem_range_self _)
      exact congrArg innerSpin.π (show first p = second p from
        Subtype.ext (duplicate.joined ⟨_,edgep⟩))

theorem inner_annulus : Nonempty (innerSpin.Base ≃ₜ Ann) := by
  obtain ⟨_,hd,hf,hr⟩ := half_marked
  exact External.double_disk_on_arcs hd _ _ (diskIn_emb false) (diskIn_emb true)
    base_cover floorArc roofArc floor_emb roof_emb hf hr arcs_apart base_cross

def sectionBase : C(↥outside,outerSpin.Base) :=
  ⟨fun x => outerSpin.π (outsideProduct (x,0)),outerSpin.π.continuous.comp
    (outsideProduct.continuous.comp (continuous_id.prodMk continuous_const))⟩

theorem outer_base : Nonempty (↥outside ≃ₜ outerSpin.Base) := by
  letI : CompactSpace ↥(range piece) := isCompact_iff_compactSpace.mp (isCompact_range piece.continuous)
  have inj : Function.Injective sectionBase := by
    intro x y h
    obtain ⟨a,e⟩ := (outerSpin.orbits (outsideProduct (x,0)) (outsideProduct (y,0))).mp h
    rw [outer_action] at e
    exact congrArg Prod.fst (outsideProduct.injective e)
  have onto : Function.Surjective sectionBase := by
    intro x
    obtain ⟨p,rfl⟩ := outerSpin.onto x
    obtain ⟨⟨s,u⟩,rfl⟩ := outsideProduct.surjective p
    refine ⟨s,(outerSpin.orbits (outsideProduct (s,0)) _).mpr ⟨u,?_⟩⟩
    rw [outer_action,zero_add]
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective sectionBase ⟨inj,onto⟩) sectionBase.continuous⟩

end SurfaceConcordance.GraphBuild.Cut
