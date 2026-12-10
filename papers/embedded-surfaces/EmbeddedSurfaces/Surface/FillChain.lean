import EmbeddedSurfaces.Surface.FillGaps

/-! The doubled axial gaps alternate with the circular hole seams. The
incidences below concern actual points of the polynomial surface. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Cycles
variable {g : ℕ}

theorem hole_embedding (i : Fin g) : IsClosedEmbedding (holeCycle i) :=
  (holeCycle i).continuous.isClosedEmbedding (LeftInverse.injective (horizontal_hole_self i))

theorem hole_range (i : Fin g) (p : surface g) : p∈range (holeCycle i) ↔
    p.val.2.2=0 ∧ (p.val.1-center i)^2+p.val.2.1^2=1 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨rfl,by change (center i+(vector z).1-center i)^2+(vector z).2^2=1; simpa using vector_sq z⟩
  · rintro ⟨hz,hs⟩
    exact ⟨circle _ _ hs,Subtype.ext (Prod.ext (show center i+(p.val.1-center i)=p.val.1 by ring) (Prod.ext rfl hz.symm))⟩

theorem holes_disjoint {i j : Fin g} (ne : i≠j) : Disjoint (range (holeCycle i)) (range (holeCycle j)) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hi' := ((hole_range i p).mp hi).2
  have hj' := ((hole_range j p).mp hj).2
  apply (not_lt_of_ge (le_of_eq (show hole j (xy p.val)=0 by unfold hole xy; dsimp; linarith)))
  exact hole_separation ne (p:=xy p.val) (by unfold hole xy; dsimp; linarith)

theorem crosses_right (i : Fin g) :
    range (holeCycle i) ∩ range (gap i).seam={holeCycle i 1} := by
  ext p
  rw [mem_inter_iff,hole_range,Span.seam_range,mem_singleton_iff,gap_lo]
  constructor
  · rintro ⟨⟨hz,e⟩,⟨hy,lo,_⟩⟩
    rw [hy] at e
    have eqx : p.val.1=center i+1 := by nlinarith [sq_nonneg (p.val.1-center i-1)]
    exact Subtype.ext (Prod.ext eqx (Prod.ext hy hz))
  · rintro rfl
    change (0=0 ∧ (center i+1-center i)^2+0^2=1) ∧ (0=0 ∧ center i+1≤center i+1 ∧ center i+1≤(gap i).hi)
    exact ⟨⟨rfl,by ring⟩,rfl,le_rfl,(gap_lo i ▸ (gap i).ordered.le)⟩

theorem crosses_left {i j : Fin g} (h : j.val=i.val+1) :
    range (holeCycle j) ∩ range (gap i).seam={holeCycle j (-1)} := by
  ext p
  rw [mem_inter_iff,hole_range,Span.seam_range,mem_singleton_iff,consecutive_end h]
  constructor
  · rintro ⟨⟨hz,e⟩,⟨hy,_,hi⟩⟩
    rw [hy] at e
    have eqx : p.val.1=center j-1 := by nlinarith [sq_nonneg (p.val.1-center j+1)]
    apply Subtype.ext
    change p.val=(center j+(vector (-1)).1,(vector (-1)).2,0)
    simpa [vector,sub_eq_add_neg] using (Prod.ext eqx (Prod.ext hy hz) : p.val=(center j-1,0,0))
  · rintro rfl
    have h' : (gap i).lo≤center j-1 := (consecutive_end h) ▸ (gap i).ordered.le
    change ((0:ℝ)=0 ∧ (center j+(vector (-1)).1-center j)^2+(vector (-1)).2^2=1) ∧
      (vector (-1)).2=0 ∧ (gap i).lo≤center j+(vector (-1)).1 ∧ center j+(vector (-1)).1≤center j-1
    simpa [vector,sub_eq_add_neg] using h'

theorem holes_gaps_disjoint {i j : Fin g} (other : j.val≠i.val) (next : j.val≠i.val+1) :
    Disjoint (range (holeCycle j)) (range (gap i).seam) := by
  apply Set.disjoint_left.mpr
  intro p hj hi
  obtain ⟨_,eqn⟩ := (hole_range j p).mp hj
  obtain ⟨hy,lo,hi'⟩ := ((gap i).seam_range p).mp hi
  rw [hy] at eqn
  rw [gap_lo] at lo
  have bds : -1≤p.val.1-center j ∧ p.val.1-center j≤1 := by
    apply abs_le.mp
    rw [←abs_one,←sq_le_sq]
    nlinarith
  by_cases earlier : j < i
  · linarith [Cycles.gap earlier]
  · have later : i.val+1<j.val := by change ¬ j.val < i.val at earlier; omega
    linarith [gap_strict later]

/-- Even positions are seams, odd positions are doubled gaps. -/
def curve (k : Fin (2*g)) : C(Circle,surface g) :=
  let i : Fin g := ⟨k.val/2,by have:=k.isLt; omega⟩
  if k.val%2=0 then holeCycle i else (gap i).seam

theorem embedded (k : Fin (2*g)) : IsClosedEmbedding (curve k) := by
  unfold curve; split <;> first | exact hole_embedding _ | exact Span.seam_embedding _

theorem consecutive_intersection {k l : Fin (2*g)} (h : l.val=k.val+1) :
    ∃ p, range (curve k) ∩ range (curve l)={p} := by
  let i : Fin g := ⟨k.val/2,by have:=k.isLt; omega⟩
  let j : Fin g := ⟨l.val/2,by have:=l.isLt; omega⟩
  by_cases a : k.val%2=0
  · have b : l.val%2≠0 := by omega
    have e : j=i := Fin.ext (by dsimp [j,i]; omega)
    simp only [curve,a,b,ite_true,ite_false]
    change ∃ _,range (holeCycle i) ∩ range (gap j).seam=_
    rw [e]
    exact ⟨_,crosses_right i⟩
  · have b : l.val%2=0 := by omega
    have e : j.val=i.val+1 := by dsimp [j,i]; omega
    simp only [curve,a,b,ite_true,ite_false]
    change ∃ _,range (gap i).seam ∩ range (holeCycle j)=_
    rw [inter_comm]
    exact ⟨_,crosses_left e⟩

theorem separated {k l : Fin (2*g)} (h : k.val+1<l.val) :
    Disjoint (range (curve k)) (range (curve l)) := by
  let i : Fin g := ⟨k.val/2,by have:=k.isLt; omega⟩
  let j : Fin g := ⟨l.val/2,by have:=l.isLt; omega⟩
  have ne : i≠j := by apply Fin.val_ne_iff.mp; change k.val/2≠l.val/2; omega
  by_cases a : k.val%2=0 <;> by_cases b : l.val%2=0 <;> simp only [curve,a,b,ite_true,ite_false]
  · exact holes_disjoint ne
  · exact holes_gaps_disjoint (Fin.val_ne_of_ne ne) (by change k.val/2≠l.val/2+1; omega)
  · exact (holes_gaps_disjoint (Fin.val_ne_of_ne ne.symm) (by change l.val/2≠k.val/2+1; omega)).symm
  · exact gaps_disjoint ne

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.embedded
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.consecutive_intersection
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.separated
