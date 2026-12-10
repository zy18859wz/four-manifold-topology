import EmbeddedSurfaces.Geometry.SeedPerimeterArcs
/-! The polygon boundary circuits cover exactly the physical vertical
perimeter. The index of the exceptional arc in odd genus is 4r+1. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.PerimeterComponents
open ProductMarking HeightBall PageGaps PagePerimeter PageOrder PageCircuit PerimeterArcs
variable {g : ℕ}

theorem circle_range {X : Type*} [TopologicalSpace X] (f : C(unitInterval,X)) (e : f 0=f 1) :
    range (circleOf f e)=range f := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    let v := AddCircle.equivIco (1:ℝ) 0 z
    have h : v.val<1 := by simpa using v.property.2
    let u : unitInterval := ⟨v.val,v.property.1,h.le⟩
    have eu : (u.val : AddCircle (1:ℝ))=z := AddCircle.coe_equivIco
    exact ⟨u,(circleOf_at f e u h).symm.trans (congrArg (circleOf f e) eu)⟩
  · rintro ⟨u,rfl⟩
    by_cases h : u.val<1
    · exact ⟨_,circleOf_at f e u h⟩
    · have hu : u=1 := Subtype.ext (le_antisymm u.property.2 (le_of_not_gt h))
      exact ⟨_,(circleOf_at f e 0 (by norm_num)).trans (e.trans (congrArg f hu.symm))⟩

def main (g : ℕ) (h : 0<g) : C(AddCircle (1:ℝ),PageBoundary.perimeter g) :=
  (sideEquiv g : C(_,_)).comp (circle g h)
def extra (r : ℕ) : C(AddCircle (1:ℝ),PageBoundary.perimeter (2*r+1)) :=
  (sideEquiv (2*r+1) : C(_,_)).comp (oddCircle r)

private theorem seen_first (g : ℕ) (hg : 0<g) (n : ℕ) (hn : n<count g) :
    range (beginPath g hg) ⊆ range (toVisit g hg n hn) := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [toVisit,Path.trans_range]
    exact (ih (by omega)).trans subset_union_left

private theorem seen_next (g : ℕ) (hg : 0<g) (n m : ℕ) (hn : n<count g) (hm : m<n) :
    range (nextPath m (by omega : m+1<count g)) ⊆ range (toVisit g hg n hn) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [toVisit,Path.trans_range]
    by_cases e : m=n
    · subst m; exact subset_union_right
    · exact (ih (by omega) (by omega)).trans subset_union_left

private theorem lift_mem (g : ℕ) (hg : 0<g) {u : Side g} (h : u∈range (loop g hg)) :
    sideEquiv g u ∈ range (main g hg) := by
  have H : u∈range (circle g hg) := by
    unfold circle
    rw [circle_range]
    exact h
  obtain ⟨z,rfl⟩ := H
  exact ⟨z,rfl⟩

theorem main_contains (g : ℕ) (hg : 0<g) (n : Fin (2*g+1)) (h : g%2=0 ∨ n.val+1≠2*g)
    (t : unitInterval) : arc g hg n t ∈ range (main g hg) := by
  let N:=count g-1
  have hN : N<count g := by dsimp [N]; have := count_pos hg; omega
  have lastN : N+1=count g := by dsimp [N]; have := count_pos hg; omega
  have take {u : Side g} (hu : u∈range (toVisit g hg N hN) ∪ range (lastPath N lastN)) :
      sideEquiv g u ∈ range (main g hg) := by
    apply lift_mem
    rw [loop,Path.trans_range]
    exact hu
  rcases n with ⟨k,hk⟩
  change sideEquiv g ((intervalEdge g hg ⟨k,hk⟩).path t) ∈ _
  by_cases fst : k=0
  · subst k
    have eqn : (intervalEdge g hg ⟨0,hk⟩).path t=beginPath g hg t := by
      apply Subtype.ext
      change Quotient.mk _ (rim (Edge.slide (lo g 0) (hi g 0) t))=Quotient.mk _ (rim (Edge.slide (-3) (left g 0) t))
      simp [lo,hi,hg.ne']
    rw [eqn]; exact take (Or.inl (seen_first g hg N hN ⟨t,rfl⟩))
  by_cases term : k=2*g
  · have eqn : (intervalEdge g hg ⟨k,hk⟩).path t=lastPath N lastN t := by
      apply Subtype.ext
      change Quotient.mk _ (rim (Edge.slide (lo g k) (hi g k) t))=Quotient.mk _ (rim (Edge.slide (right g (mate g (visit g N))) 5 t))
      have e : k-1=mate g (visit g N) := by have := last lastN; omega
      simp only [lo,if_neg fst,hi,if_pos term,e]
    rw [eqn]; exact take (Or.inr ⟨t,rfl⟩)
  · have hk' : k-1+1<2*g := by omega
    change g%2=0 ∨ k+1≠2*g at h
    obtain ⟨m,hm,em⟩ := (edge_visited hk').mpr (by omega)
    have eqn : (intervalEdge g hg ⟨k,hk⟩).path t=nextPath m hm t := by
      apply Subtype.ext
      change Quotient.mk _ (rim (Edge.slide (lo g k) (hi g k) t))=Quotient.mk _ (rim
        (Edge.slide (right g (mate g (visit g m))) (left g (mate g (visit g m)+1)) t))
      simp [lo,hi,fst,term,em,Nat.sub_add_cancel (show 1≤k by omega)]
    rw [eqn]
    exact take (Or.inl (seen_next g hg N m hN (by omega) ⟨t,rfl⟩))

theorem exceptional (r : ℕ) (t : unitInterval) :
    arc (2*r+1) (by omega) ⟨4*r+1,by omega⟩ t = sideEquiv _ (oddGap r t) := by
  let g:=2*r+1
  let k:=4*r
  have h : k+1<2*g := by dsimp [g,k]; omega
  have m := mark_bounds (show k<2*g by omega)
  have M := mark_bounds h
  have gap := (gapEdge h).strict
  have bt : Edge.slide (right g k) (left g (k+1)) t ∈ Icc (0:ℝ) 2 := by
    unfold Edge.slide
    exact ⟨by nlinarith [m.1,m.2.1,mul_nonneg t.property.1 (sub_nonneg.mpr gap.le)],
      by nlinarith [M.2.1,M.2.2,mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr gap.le)]⟩
  apply Subtype.ext
  change Quotient.mk _ (rim (Edge.slide (lo g (k+1)) (hi g (k+1)) t))=
    Quotient.mk _ (PageGaps.gap g (slot (lastDisk r) false) _ t)
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  have eqn : slot (lastDisk r) false=k := (last_slots r).1
  simp only [lo, Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,hi,if_neg (show k+1≠2*g by omega)]
  rw [rim_top bt]
  refine Prod.ext ?_ rfl
  change Edge.slide (right g k) (left g (k+1)) t -1 =
    ((position (slot (lastDisk r) false):ℝ)+1+t.val*((position (slot (lastDisk r) false+1):ℝ)-1-(position (slot (lastDisk r) false)+1)))/(16*radius g)
  rw [eqn]; unfold Edge.slide right left; ring

theorem even_surjective (r : ℕ) (hr : 0<r) : Surjective (main (2*r) (by omega)) := by
  intro x
  obtain ⟨⟨i,t⟩,rfl⟩:=cover_surjective (2*r) (by omega) x
  exact main_contains _ (by omega) i (Or.inl (by omega)) t

theorem odd_union (r : ℕ) :
    range (main (2*r+1) (by omega)) ∪ range (extra r)=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨⟨i,t⟩,rfl⟩:=cover_surjective (2*r+1) (by omega) x
  by_cases e : i.val+1=2*(2*r+1)
  · have E : i=⟨4*r+1,by omega⟩ := Fin.ext (show i.val=4*r+1 by omega)
    rw [E]; apply Or.inr
    change arc (2*r+1) (by omega) ⟨4*r+1,by omega⟩ t ∈ _
    rw [exceptional]
    have exists_z : oddGap r t ∈ range (oddCircle r) := by
      unfold oddCircle
      rw [circle_range]
      exact ⟨t,rfl⟩
    obtain ⟨z,eqn⟩ := exists_z
    exact ⟨z,congrArg (sideEquiv _) eqn⟩
  · exact Or.inl (main_contains _ (by omega) i (Or.inr e) t)

end EmbeddedSurfaces.Geometry.Seed.PerimeterComponents
#print axioms EmbeddedSurfaces.Geometry.Seed.PerimeterComponents.even_surjective
#print axioms EmbeddedSurfaces.Geometry.Seed.PerimeterComponents.odd_union
