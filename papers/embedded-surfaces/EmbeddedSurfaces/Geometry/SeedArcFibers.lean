import EmbeddedSurfaces.Geometry.SeedPerimeterComponents
/-! The closure of each free arc is joined to its successor and predecessor.
These are all the fibers of the parametrization of the physical perimeter. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.ArcFibers
open ProductMarking PageOrder PagePerimeter PerimeterArcs PageGaps
variable {g : ℕ}
abbrev Index (g : ℕ) := Fin (2*g+1)

def next (g : ℕ) (i : Index g) : Index g :=
  if h : i.val<2*g then ⟨mate g i.val+1,by have := mate_lt h; omega⟩ else 0

def time (g : ℕ) (i : Index g) (s : unitInterval) := Edge.slide (lo g i) (hi g i) s

private theorem bounds (hg : 0<g) (i : Index g) (s : unitInterval) :
    time g i s ∈ Icc (lo g i) (hi g i) := by
  have h := (intervalEdge g hg i).strict
  unfold time Edge.slide
  exact ⟨by linarith [mul_nonneg s.property.1 (sub_nonneg.mpr h.le)],by nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr h.le)]⟩
private theorem textbox (hg : 0<g) (i : Index g) (s : unitInterval) :
    time g i s ∈ Icc (-3:ℝ) 5 :=
  ⟨(intervalEdge g hg i).lower.trans (bounds hg i s).1,(bounds hg i s).2.trans (intervalEdge g hg i).upper⟩

private theorem apart (i j : Index g) (h : i<j) : hi g i < lo g j := by
  have A:=i.isLt; have B:=j.isLt
  have e : i.val<j.val := h
  rw [hi,if_neg (show i.val≠2*g by omega),lo,if_neg (show j.val≠0 by omega)]
  have hi := mark_bounds (show i.val<2*g by omega)
  rcases (show i.val≤j.val-1 by omega).lt_or_eq with lt|e
  · exact hi.2.1.trans ((separated (g:=g) lt).trans (mark_bounds (show j.val-1<2*g by omega)).2.1)
  · simpa [←e] using hi.2.1

private theorem clock_inj (hg : 0<g) (i j : Index g) (s t : unitInterval)
    (h : time g i s=time g j t) : i=j ∧ s=t := by
  have I : i=j := by
    rcases lt_trichotomy i j with e|e|e
    · exact False.elim ((apart i j e).not_ge ((bounds hg j t).1.trans (h ▸ (bounds hg i s).2)))
    · exact e
    · exact False.elim ((apart j i e).not_ge ((bounds hg i s).1.trans (h.symm ▸ (bounds hg j t).2)))
  subst j
  refine ⟨rfl,Subtype.ext ?_⟩
  change _+s.val*_= _+t.val*_ at h
  exact (mul_left_inj' (sub_pos.mpr (intervalEdge g hg i).strict).ne').mp (add_left_cancel h)

private theorem south_clock (hg : 0<g) (i : Index g) (s : unitInterval) :
    (time g i s= -3 → i.val=0 ∧ s=0) ∧ (time g i s=5 → i.val=2*g ∧ s=1) := by
  constructor
  · intro h
    have e : time g (0:Index g) 0= -3 := by simp [time,Edge.slide,lo]
    obtain ⟨eqn,rfl⟩ := clock_inj hg i 0 s 0 (h.trans e.symm); exact ⟨congrArg Fin.val eqn,rfl⟩
  · intro h
    let last : Index g := ⟨2*g,by omega⟩
    have e : time g last 1=5 := by simp [time,Edge.slide,hi,last]
    obtain ⟨eqn,rfl⟩ := clock_inj hg i last s 1 (h.trans e.symm); exact ⟨congrArg Fin.val eqn,rfl⟩

private theorem at_port (hg : 0<g) (n : Index g) (s : unitInterval) (i : Fin g) (c : Bool)
    (u : unitInterval) (eqn : rim (time g n s) = port i c u) :
    (s=0 ∧ n.val=slot i c+1 ∧ u=rightParam c) ∨ (s=1 ∧ n.val=slot i c ∧ u=leftParam c) := by
  have tg := tag_of_port eqn
  have E:=intervalEdge g hg n
  have stop : s=0 ∨ s=1 := by
    by_contra! H
    have hp : 0<s.val := lt_of_le_of_ne s.property.1 (fun h => H.1 (Subtype.ext h.symm))
    have hq : s.val<1 := lt_of_le_of_ne s.property.2 (fun h => H.2 (Subtype.ext h))
    apply E.free i c u
    rw [←tg]; unfold time Edge.slide
    exact ⟨by linarith [mul_pos hp (sub_pos.mpr E.strict)],by nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr E.strict)]⟩
  have f := tag_bounds i c u
  have m := mark_bounds (slot_lt i c)
  have N:=n.isLt
  rcases stop with rfl|rfl
  · left; refine ⟨rfl,?_⟩
    have nz : n.val≠0 := by intro e; simp [time,Edge.slide,lo,e] at tg; linarith [f.1,m.1]
    obtain ⟨j,b,h⟩ := slot_onto (show n.val-1<2*g by omega)
    simp [time,Edge.slide,lo,nz,←h,right_port] at eqn
    obtain ⟨rfl,rfl,p⟩:=port_unique eqn
    exact ⟨by omega,p.symm⟩
  · right; refine ⟨rfl,?_⟩
    have nz : n.val≠2*g := by intro e; simp [time,Edge.slide,hi,e] at tg; linarith [f.2,m.2.2]
    obtain ⟨j,b,h⟩ := slot_onto (show n.val<2*g by omega)
    simp [time,Edge.slide,hi,←h,(slot_lt j b).ne,left_port] at eqn
    obtain ⟨rfl,rfl,p⟩:=port_unique eqn
    exact ⟨h.symm,p.symm⟩

theorem successor (g : ℕ) (hg : 0<g) (n : Index g) : arc g hg n 1 = arc g hg (next g n) 0 := by
  apply Subtype.ext
  change Quotient.mk _ (rim (time g n 1))=Quotient.mk _ (rim (time g (next g n) 0))
  have N:=n.isLt
  by_cases hn : n.val<2*g
  · obtain ⟨j,b,e⟩ := slot_onto hn
    have key : mate g n.val=slot j (!b) := by rw [←e,mate_slot]
    simp [time,Edge.slide,hi,lo,next,←e,slot_lt,(slot_lt j b).ne,mate_slot,left_port,right_port]
    exact Quotient.sound (Or.inr ⟨j,b,leftParam b,rfl,by simp [rightParam]⟩)
  · have H : n.val=2*g := by omega
    simp [time,Edge.slide,hi,lo,next,hn,H]
    exact congrArg Subtype.val (south_nodes (terminal g (2*g-1) (by omega)).finish (initial g hg).start)

theorem fiber (g : ℕ) (hg : 0<g) (i j : Index g) (s t : unitInterval) :
    arc g hg i s = arc g hg j t ↔ (i=j ∧ s=t) ∨
      (s=1 ∧ t=0 ∧ j=next g i) ∨ (s=0 ∧ t=1 ∧ i=next g j) := by
  constructor
  · intro h
    have e := Quotient.exact (congrArg Subtype.val h)
    change (pairing g).r (rim (time g i s)) (rim (time g j t)) at e
    rcases e with raw|⟨v,b,w,A,B⟩
    · rcases rim_fiber (textbox hg i s) (textbox hg j t) raw with e|⟨a,b⟩|⟨a,b⟩
      · exact Or.inl (clock_inj hg i j s t e)
      · obtain ⟨ia,rfl⟩:=(south_clock hg i s).1 a; obtain ⟨jb,rfl⟩:=(south_clock hg j t).2 b
        exact Or.inr (Or.inr ⟨rfl,rfl,Fin.ext (by simp [next,jb,ia])⟩)
      · obtain ⟨ia,rfl⟩:=(south_clock hg i s).2 a; obtain ⟨jb,rfl⟩:=(south_clock hg j t).1 b
        exact Or.inr (Or.inl ⟨rfl,rfl,Fin.ext (by simp [next,jb,ia])⟩)
    · rcases at_port hg i s v b w A with ⟨rfl,ia,wa⟩|⟨rfl,ia,wa⟩ <;>
        rcases at_port hg j t v (!b) w B with ⟨rfl,jb,wb⟩|⟨rfl,jb,wb⟩
      · cases b <;> simp [rightParam,leftParam] at wa wb <;> exact False.elim (by simp_all)
      · exact Or.inr (Or.inr ⟨rfl,rfl,Fin.ext (by simp [next,jb,slot_lt,mate_slot,ia])⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl,Fin.ext (by simp [next,ia,slot_lt,mate_slot,jb])⟩)
      · cases b <;> simp [leftParam] at wa wb <;> exact False.elim (by simp_all)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · rfl
    · exact successor g hg i
    · exact (successor g hg j).symm

end EmbeddedSurfaces.Geometry.Seed.ArcFibers
#print axioms EmbeddedSurfaces.Geometry.Seed.ArcFibers.fiber
