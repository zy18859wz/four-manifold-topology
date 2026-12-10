import EmbeddedSurfaces.Geometry.SeedProductMarking
/-! The actual pairing permutation of the disk ports, enumerated in the
order met by the boundary component containing the south point. -/
namespace EmbeddedSurfaces.Geometry.Seed.PageOrder
open ProductMarking
def mate (g k : ℕ) := if 4*(k/4)+3 < 2*g then 4*(k/4)+(k%4+2)%4
  else 4*(k/4)+(k%2+1)%2
def count (g : ℕ) := 2*g-g%2
def visit (g n : ℕ) := if 4*(n/4)+3 < 2*g then 4*(n/4)+(4-n%4)%4 else n

theorem slot_onto {g k : ℕ} (hk : k<2*g) : ∃ (i : Fin g) (b : Bool), slot i b=k := by
  let f : Fin g × Bool → Fin (2*g) := fun z => ⟨slot z.1 z.2,slot_lt _ _⟩
  have h : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    intro x y e
    exact Prod.ext (slot_unique (congrArg Fin.val e)).1 (slot_unique (congrArg Fin.val e)).2,
    by simp [Nat.mul_comm]⟩
  obtain ⟨⟨i,b⟩,e⟩ := h.2 ⟨k,hk⟩
  exact ⟨i,b,congrArg Fin.val e⟩

theorem mate_slot {g : ℕ} (i : Fin g) (b : Bool) : mate g (slot i b)=slot i (!b) := by
  have h := i.isLt
  unfold slot mate
  cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> omega

theorem mate_lt {g k : ℕ} (h : k<2*g) : mate g k < 2*g := by
  obtain ⟨i,b,rfl⟩ := slot_onto h
  rw [mate_slot]; exact slot_lt _ _

theorem count_pos {g : ℕ} (h : 0<g) : 0<count g := by unfold count; omega
theorem first (g : ℕ) : visit g 0=0 := by simp [visit]
theorem visit_lt {g n : ℕ} (h : n<count g) : visit g n < 2*g := by
  unfold count at h; unfold visit; split <;> omega

theorem advance {g n : ℕ} (h : n+1<count g) : mate g (visit g n)+1 = visit g (n+1) := by
  unfold count at h; unfold mate visit; split_ifs <;> omega

theorem last {g n : ℕ} (h : n+1=count g) : mate g (visit g n)+1 = 2*g := by
  unfold count at h; unfold mate visit; split_ifs <;> omega

/-- Every bank contributes one visit. In odd genus only the second bank of
the extra last disk belongs to the separate gap circle. -/
theorem covers {g k : ℕ} (hk : k<2*g) :
    (∃ n, n<count g ∧ visit g n=k) ↔ (g%2=0 ∨ k+1<2*g) := by
  constructor
  · rintro ⟨n,h,e⟩; unfold count at h; unfold visit at e; split at e <;> omega
  · intro h
    refine ⟨visit g k,?_,?_⟩
    · unfold visit count; split <;> omega
    · unfold visit; split_ifs <;> omega

theorem once {g n m : ℕ} (h : n<count g) (k : m<count g) (e : visit g n=visit g m) : n=m := by
  unfold count at h k; unfold visit at e; split_ifs at e <;> omega
theorem edge_visited {g k : ℕ} (hk : k+1<2*g) :
    (∃ n, n+1<count g ∧ mate g (visit g n)=k) ↔ (g%2=0 ∨ k+2≠2*g) := by
  constructor
  · rintro ⟨n,h,e⟩
    unfold count at h; unfold mate visit at e; split_ifs at e <;> omega
  · intro h
    refine ⟨visit g (mate g k),?_,?_⟩
    · unfold visit mate count; split_ifs <;> omega
    · unfold mate visit; split_ifs <;> omega

end EmbeddedSurfaces.Geometry.Seed.PageOrder
#print axioms EmbeddedSurfaces.Geometry.Seed.PageOrder.advance
#print axioms EmbeddedSurfaces.Geometry.Seed.PageOrder.covers
