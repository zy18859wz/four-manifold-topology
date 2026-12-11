import SurfaceConcordance.EightJSJCut

/-! Two concrete circle actions and the complete exceptional locus of
the inner piece. Multiplicity is measured by the actual stabilizer. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band

def copy : Bool → C(↥wedge,↥other) | false => first | true => second

theorem copy_inj (i : Bool) : Function.Injective (copy i) := by
  cases i
  · exact fun _ _ h => Subtype.ext (duplicate.inj_left (congrArg Subtype.val h))
  · exact fun _ _ h => Subtype.ext (duplicate.inj_right (congrArg Subtype.val h))

theorem copy_exhaust (x : ↥other) : ∃ i y,copy i y = x := by
  have h : x.val ∈ range duplicate.L ∪ range duplicate.R := by rw [duplicate.exhaust]; trivial
  rcases h with ⟨y,e⟩|⟨y,e⟩
  · have t : duplicate.L y ∈ other := e.symm ▸ x.property
    exact ⟨false,⟨y,t⟩,Subtype.ext e⟩
  · have t : duplicate.R y ∈ other := e.symm ▸ x.property
    exact ⟨true,⟨y,t⟩,Subtype.ext e⟩

theorem coherent_spin : ∃ w : Spin ↥other, ∀ (i : Bool) a p,
    w.act (a,copy i p) = copy i (longitudinalSpin.act (a,p)) := by
  have all (x : ↥other) : x ∈ range first ∨ x ∈ range second := by
    obtain ⟨i,z,rfl⟩ := copy_exhaust x
    cases i
    · exact .inl (mem_range_self _)
    · exact .inr (mem_range_self _)
  obtain ⟨w,l,r⟩ := fuse first second (copy_inj false) (copy_inj true) all longitudinalSpin longitudinalSpin (by
    intro a p q e
    obtain ⟨x,h,k⟩ := (duplicate.cross p.val q.val).mp (congrArg Subtype.val e)
    change x.val = p.val at h
    change x.val = q.val at k
    have ep : q = p := Subtype.ext (k.symm.trans h)
    subst q
    exact Subtype.ext (duplicate.joined ⟨_,preserves_edge a p (h ▸ x.property)⟩))

  exact ⟨w,fun i => by cases i; exact l; exact r⟩

def innerSpin := coherent_spin.choose
theorem spin_copy (i : Bool) (a : Cycle) (x : ↥wedge) :
    innerSpin.act (a,copy i x) = copy i (longitudinalSpin.act (a,x)) :=
  coherent_spin.choose_spec i a x

theorem inner_inj : Function.Injective inner :=
  fun _ _ h => attach.inj_right (congrArg Subtype.val h)
theorem port_inj : Function.Injective port :=
  fun _ _ h => window_inj (congrArg Subtype.val h)

theorem wedge_exhaust (x : ↥wedge) : (∃ p,port p = x) ∨ (∃ v,inner v = x) := by
  rcases x with ⟨x,⟨p,rfl⟩|⟨v,rfl⟩⟩
  · exact .inl ⟨p,rfl⟩
  · exact .inr ⟨v,rfl⟩

theorem fixed_inner (i : Bool) (r : I) (θ s a : Cycle) :
    innerSpin.act (a,copy i (inner (Klein.lay r (θ,s)))) = copy i (inner (Klein.lay r (θ,s))) ↔
      a = 0 ∨ (a = half ∧ (r:ℝ) = 1/2 ∧ (θ = 0 ∨ θ = half)) := by
  rw [spin_copy,acts_inner,(copy_inj i).eq_iff,inner_inj.eq_iff]
  exact Klein.stabilizer _ _ _ _

theorem fixed_port (i : Bool) (z : Ann × I) (a : Cycle) :
    innerSpin.act (a,copy i (port z)) = copy i (port z) ↔ a = 0 := by
  rw [spin_copy,acts_port,(copy_inj i).eq_iff,port_inj.eq_iff]
  constructor
  · exact fun h => add_eq_left.mp (congrArg (fun p : Ann × I => p.1.2) h)
  · rintro rfl; exact annSpin.zero z

def pin : Bool → Cycle | false => 0 | true => half
theorem pin_inj : Function.Injective pin := by
  rintro (_|_) (_|_) <;> simp [pin,half_ne_zero,Ne.symm half_ne_zero]

theorem pin_neg (i : Bool) : pin i = -pin i := by
  apply (Klein.neg_fixed _).mpr
  cases i
  · exact .inl rfl
  · exact .inr rfl

def axis (i : Bool) (t : Cycle) := Klein.lay Concat.mid (pin i,t)
def singular (i : Bool × Bool) : ↥other := copy i.1 (inner (axis i.2 0))

theorem axis_rotate (i : Bool) (t a : Cycle) :
    vSpin.act (a,axis i t) = axis i (t+a) := rfl

theorem axis_fixed (i : Bool) (t : Cycle) :
    Klein.advance half (axis i t) = axis i t := by
  apply (Klein.stabilizer _ _ _ _).mpr
  exact .inr ⟨rfl,rfl,(Klein.neg_fixed _).mp (pin_neg i)⟩

theorem axis_off (i : Bool) (t : Cycle) : axis i t ∉ range torus := by
  rintro ⟨⟨u,v⟩,h⟩
  have e := axis_fixed i t
  rw [← h] at e
  rcases (Klein.stabilizer 0 u v half).mp e with a|⟨_,b,_⟩
  · exact half_ne_zero a
  · norm_num at b

theorem axis_interior (i : Bool) (t : Cycle) : attach.R (axis i t) ∉ edge := by
  have no (q : Q) (e : attach.L q = attach.R (axis i t)) : False := by
    obtain ⟨a,_,h⟩ := (attach.cross _ _).mp e
    exact axis_off i t ⟨parallels a,h⟩
  rintro (⟨q,_,e⟩|⟨q,_,e⟩|⟨v,⟨p,_,h⟩,e⟩)
  · exact no q e
  · exact no q e
  · exact axis_off i t ⟨p,h.trans (attach.inj_right e)⟩

theorem axis_unique {i j : Bool} {s t : Cycle} (e : axis i s = axis j t) : i = j := by
  rcases (joint.eq _ _).mp e with h|h
  · exact pin_inj (congrArg (fun z : Ann × Cycle => z.1.2) h).symm
  · have a : pin j = -pin i := congrArg (fun z : Ann × Cycle => z.1.2) h
    exact pin_inj ((pin_neg i).trans a.symm)

theorem no_switch (i j : Bool) (s t : Cycle) :
    first (inner (axis i s)) ≠ second (inner (axis j t)) := by
  intro h
  obtain ⟨z,hz,_⟩ := (duplicate.cross (attach.R (axis i s)) (attach.R (axis j t))).mp
    (congrArg Subtype.val h)
  change z.val = attach.R (axis i s) at hz
  exact axis_interior i s (hz ▸ z.property)

theorem spin_singular (i : Bool × Bool) (t : Cycle) :
    innerSpin.act (t,singular i) = copy i.1 (inner (axis i.2 t)) := by
  rw [singular,spin_copy,acts_inner,axis_rotate,zero_add]

theorem singular_separated (i j : Bool × Bool) (s t : Cycle)
    (e : innerSpin.act (s,singular i) = innerSpin.act (t,singular j)) : i = j := by
  rw [spin_singular,spin_singular] at e
  obtain ⟨l,i⟩ := i
  obtain ⟨r,j⟩ := j
  cases l <;> cases r
  · exact Prod.ext rfl (axis_unique (inner_inj (copy_inj false e)))
  · exact (no_switch _ _ _ _ e).elim
  · exact (no_switch _ _ _ _ e.symm).elim
  · exact Prod.ext rfl (axis_unique (inner_inj (copy_inj true e)))

/-- A complete characterization of the stabilizer. Exactly four disjoint
orbits have stabilizer {0,1/2}; every other point has trivial stabilizer. -/
theorem inner_stabilizer (x : ↥other) (a : Cycle) :
    innerSpin.act (a,x) = x ↔ a = 0 ∨ (a = half ∧
      ∃ (i : Bool × Bool) (t : Cycle),innerSpin.act (t,singular i) = x) := by
  constructor
  · obtain ⟨i,p,rfl⟩ := copy_exhaust x
    rcases wedge_exhaust p with ⟨z,rfl⟩|⟨v,rfl⟩
    · exact fun h => .inl ((fixed_port _ _ _).mp h)
    obtain ⟨⟨⟨r,θ⟩,s⟩,rfl⟩ := joint.surj v
    intro h
    rcases (fixed_inner i r θ s a).mp h with e|⟨e,b,c⟩
    · exact .inl e
    have rr : r = Concat.mid := Subtype.ext b
    subst r
    right
    refine ⟨e,?_⟩
    rcases c with rfl|rfl
    · exact ⟨(i,false),s,spin_singular _ _⟩
    · exact ⟨(i,true),s,spin_singular _ _⟩
  · rintro (rfl|⟨rfl,k,t,rfl⟩)
    · exact innerSpin.zero _
    · rw [spin_singular,spin_copy,acts_inner]
      exact congrArg (copy k.1 ∘ inner) (axis_fixed k.2 t)

end SurfaceConcordance.GraphBuild.Cut
