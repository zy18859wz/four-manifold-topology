import SurfaceConcordance.BlockSpin
import SurfaceConcordance.BlockPieces

/-! Glue the longitudinal action. The overlap at the annular seam and
the whole residual boundary of each half are checked pointwise. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Cut
open Cyclic

def port : C(Ann × I,↥wedge) :=
  ⟨fun z => ⟨window z,.inl ⟨z,rfl⟩⟩,window.continuous.subtype_mk _⟩
def inner : C(V,↥wedge) :=
  ⟨fun z => ⟨attach.R z,.inr ⟨z,rfl⟩⟩,attach.R.continuous.subtype_mk _⟩
def seamPoint (z : Ann) := ((adjust z.1,z.2),(1:I))

theorem port_seam (z : Ann) : port (seamPoint z) = inner (sideAnn z) := by
  apply Subtype.ext
  change attach.L (big (adjust z.1,z.2),1) = attach.R (sideAnn z)
  rw [adjust_eq]
  exact attach.joined z

theorem wedge_spin : ∃ w : Spin ↥wedge,
    (∀ a p, w.act (a,port p) = port (annSpin.act (a,p))) ∧
    (∀ a q, w.act (a,inner q) = inner (vSpin.act (a,q))) := by
  have i : Function.Injective port := fun _ _ h => window_inj (congrArg Subtype.val h)
  have j : Function.Injective inner := fun _ _ h => attach.inj_right (congrArg Subtype.val h)
  apply fuse port inner i j
  · rintro ⟨x,⟨p,rfl⟩|⟨q,rfl⟩⟩
    · exact .inl ⟨p,rfl⟩
    · exact .inr ⟨q,rfl⟩
  · intro a p v e
    obtain ⟨z,_,k⟩ := (attach.cross (big p.1,p.2) v).mp (congrArg Subtype.val e)
    change sideAnn z = v at k
    subst v
    have h := i (e.trans (port_seam z).symm)
    subst p
    exact port_seam (z.1,z.2+a)

def longitudinalSpin := wedge_spin.choose
theorem acts_port (a p) : longitudinalSpin.act (a,port p) = port (annSpin.act (a,p)) :=
  wedge_spin.choose_spec.1 a p
theorem acts_inner (a v) : longitudinalSpin.act (a,inner v) = inner (vSpin.act (a,v)) :=
  wedge_spin.choose_spec.2 a v

theorem rest_rotate (t : I) (x a : Cycle) (h : big (t,x) ∈ restA) : big (t,x+a) ∈ restA := by
  obtain ⟨c,_⟩ := surface_closed.2
  intro k
  rw [External.annulus_interior ⟨c⟩ annular annular_closed.injective] at k
  obtain ⟨⟨r,y⟩,m,e⟩ := k
  have l : adjust r = t := congrArg Prod.fst (big_inj ((adjust_eq r y).trans e))
  apply h
  rw [External.annulus_interior ⟨c⟩ annular annular_closed.injective]
  exact ⟨(r,x),m,(adjust_eq r x).symm.trans (by rw [l])⟩

theorem preserves_edge (a : Cycle) (p : ↥wedge) (h : p.val ∈ edge) :
    (longitudinalSpin.act (a,p)).val ∈ edge := by
  have atQ (s : Surface) (t : I) (e : attach.L (s,t) = p.val) :
      ∃ z : Ann, p = port (z,t) ∧ big z = s := by
    obtain ⟨z,hz⟩ := (window_iff s t).mp (e.symm ▸ p.property)
    refine ⟨z,Subtype.ext ?_,hz⟩
    change p.val = attach.L (big z,t)
    rw [hz,e]
  rcases h with ⟨⟨s,t⟩,⟨_,ht⟩,e⟩ | ⟨⟨s,t⟩,⟨hs,ht⟩,e⟩ | ⟨v,⟨b,hb,k⟩,e⟩
  · obtain ⟨⟨r,x⟩,rfl,_⟩ := atQ s t e
    rw [acts_port]
    exact .inl ⟨(big (r,x+a),t),⟨mem_univ _,ht⟩,rfl⟩
  · obtain ⟨⟨r,x⟩,rfl,hx⟩ := atQ s t e
    rw [acts_port]
    have hr : big (r,x) ∈ restA := hx.symm ▸ hs
    exact .inr (.inl ⟨(big (r,x+a),t),⟨rest_rotate r x a hr,ht⟩,rfl⟩)
  · rw [← back_range] at hb
    obtain ⟨⟨r,x⟩,rfl⟩ := hb
    subst v
    have ep : p = inner (torus (back (r,x))) := Subtype.ext e.symm
    rw [ep,acts_inner]
    have mem : back (r,x+a) ∈ (interior (range parallels))ᶜ := by
      rw [← back_range]; exact mem_range_self _
    exact .inr (.inr ⟨torus (back (r,x+a)),⟨_,mem,rfl⟩,rfl⟩)

def first : C(↥wedge,↥other) :=
  ⟨fun z => ⟨duplicate.L z.val,z.property⟩,
    (duplicate.L.continuous.comp continuous_subtype_val).subtype_mk _⟩
def second : C(↥wedge,↥other) :=
  ⟨fun z => ⟨duplicate.R z.val,z.property⟩,
    (duplicate.R.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem other_spin : Nonempty (Spin ↥other) := by
  have i : Function.Injective first :=
    fun _ _ e => Subtype.ext (duplicate.inj_left (congrArg Subtype.val e))
  have j : Function.Injective second :=
    fun _ _ e => Subtype.ext (duplicate.inj_right (congrArg Subtype.val e))
  have all (x : ↥other) : x ∈ range first ∨ x ∈ range second := by
    have h : x.val ∈ range duplicate.L ∪ range duplicate.R := by rw [duplicate.exhaust]; trivial
    rcases h with ⟨y,e⟩|⟨y,e⟩
    · have t : duplicate.L y ∈ other := e.symm ▸ x.property
      exact .inl ⟨⟨y,t⟩,Subtype.ext e⟩
    · have t : duplicate.R y ∈ other := e.symm ▸ x.property
      exact .inr ⟨⟨y,t⟩,Subtype.ext e⟩
  obtain ⟨w,_⟩ := fuse first second i j all longitudinalSpin longitudinalSpin (by
    intro a p q e
    obtain ⟨x,h,k⟩ := (duplicate.cross p.val q.val).mp (congrArg Subtype.val e)
    change x.val = p.val at h
    change x.val = q.val at k
    have ep : q = p := Subtype.ext (k.symm.trans h)
    subst q
    exact Subtype.ext (duplicate.joined ⟨_,preserves_edge a p (h ▸ x.property)⟩))
  exact ⟨w⟩

end Cut
end SurfaceConcordance.GraphBuild

