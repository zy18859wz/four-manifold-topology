import SurfaceConcordance.EightJSJConnected

/-! Actual orbit spaces for the compact circle actions. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Spin
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (s : Spin X)

def orbitRel : Setoid X where
  r x y := ∃ a, s.act (a,x) = y
  iseqv := {
    refl := fun x => ⟨0,s.zero x⟩
    symm := by
      rintro x y ⟨a,rfl⟩
      exact ⟨-a,by rw [← s.add,neg_add_cancel,s.zero]⟩
    trans := by
      rintro x y z ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨b+a,s.add _ _ _⟩ }

abbrev Base := Quotient s.orbitRel
def π : C(X,s.Base) := ⟨Quotient.mk _,continuous_quot_mk⟩
theorem onto : Function.Surjective s.π := Quotient.mk_surjective
theorem orbits (x y : X) : s.π x = s.π y ↔ ∃ a,s.act (a,x) = y := Quotient.eq
theorem projected (a x) : s.π (s.act (a,x)) = s.π x := ((s.orbits _ _).mpr ⟨a,rfl⟩).symm

theorem π_open : IsOpenQuotientMap s.π := by
  refine ⟨s.onto,s.π.continuous,?_⟩
  intro U op
  have h : s.π ⁻¹' (s.π '' U) = ⋃ a : Cycle, (fun x => s.act (a,x)) ⁻¹' U := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨a,h⟩ := (s.orbits x y).mp e.symm
      exact ⟨a,show s.act (a,x) ∈ U from h.symm ▸ hy⟩
    · rintro ⟨a,ha⟩
      exact ⟨_,ha,s.projected a x⟩
  rw [← (show IsQuotientMap s.π from isQuotientMap_quotient_mk').isOpen_preimage,h]
  exact isOpen_iUnion fun a => op.preimage
    (s.act.continuous.comp (continuous_const.prodMk continuous_id))

instance base_hausdorff [CompactSpace X] [T2Space X] : T2Space s.Base := by
  apply (t2Space_iff_of_isOpenQuotientMap s.π_open).mpr
  have e : {p : X × X | s.π p.1 = s.π p.2} =
      range (fun z : Cycle × X => (z.2,s.act z)) := by
    ext ⟨x,y⟩
    exact ⟨fun h => by
      obtain ⟨a,rfl⟩ := (s.orbits x y).mp h
      exact ⟨(a,x),rfl⟩,by
        rintro ⟨⟨a,u⟩,k⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
        exact (s.projected a u).symm⟩
  rw [e]
  exact (isCompact_range (continuous_snd.prodMk s.act.continuous)).isClosed

variable (r : Spin Y) (g : C(X,Y)) (eq : ∀ a x,r.act (a,g x) = g (s.act (a,x)))
def induced (h : ∀ a x,r.act (a,g x) = g (s.act (a,x))) : C(s.Base,r.Base) := by
  let f : s.Base → r.Base := Quotient.lift (fun x => r.π (g x)) (by
    rintro x y ⟨a,rfl⟩
    rw [← h,r.projected])
  exact ⟨f,s.π_open.isQuotientMap.continuous_iff.mpr (r.π.continuous.comp g.continuous)⟩

include eq in
theorem induced_inj (i : Function.Injective g) : Function.Injective (s.induced r g eq) := by
  intro x y e
  obtain ⟨x,rfl⟩ := s.onto x
  obtain ⟨y,rfl⟩ := s.onto y
  obtain ⟨a,ha⟩ := (r.orbits (g x) (g y)).mp e
  exact (s.orbits _ _).mpr ⟨a,i ((eq a x).symm.trans ha)⟩

end Spin

def vBase : C(Ann,vSpin.Base) :=
  ⟨fun z => vSpin.π (joint.q (z,0)),
    vSpin.π.continuous.comp (joint.continuous_q.comp (continuous_id.prodMk continuous_const))⟩

theorem vBase_rep (z : Ann) (t : Cycle) : vBase z = vSpin.π (joint.q (z,t)) := by
  refine (vSpin.orbits _ _).mpr ⟨t,?_⟩
  change joint.q (z,0+t) = _
  rw [zero_add]

theorem vBase_onto : Function.Surjective vBase := by
  intro p
  obtain ⟨v,rfl⟩ := vSpin.onto p
  obtain ⟨⟨z,t⟩,rfl⟩ := joint.surj v
  exact ⟨z,vBase_rep z t⟩

theorem vBase_eq (z w : Ann) : vBase z = vBase w ↔ w = z ∨ w = joint.d z := by
  constructor
  · intro e
    obtain ⟨a,h⟩ := (vSpin.orbits (joint.q (z,0)) (joint.q (w,0))).mp e
    change joint.q (z,0+a) = joint.q (w,0) at h
    rcases (joint.eq _ _).mp h with k|k
    · exact .inl (congrArg Prod.fst k)
    · exact .inr (congrArg Prod.fst k)
  · rintro (rfl|rfl)
    · rfl
    · exact ((vBase_rep (joint.d z) (0+Band.half)).trans
        (congrArg vSpin.π (joint.q_turn (z,0)))).symm

end SurfaceConcordance.GraphBuild.Cut
