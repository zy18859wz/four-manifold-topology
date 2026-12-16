module

public import Brunnian.Bouquet.Model

/-!
# The closed strips separated by the odd hyperplanes

The two extreme strips extend to infinity. In each strip there is just
one component of the standard link. The interval decomposition also
covers the case of a single component, when there are no walls.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function

def divider {m : ℕ} (i : Fin (m-1)) : ℝ := 2 * (i.val : ℝ) + 1

def wall (m : ℕ) (x : ℝ) : Prop := ∃ j : Fin (m-1), x = divider (m := m) j

variable {m n : ℕ} {i j : Fin m} {x : ℝ}

theorem divider_lt {i j : Fin (m-1)} (h : i < j) :
    divider (m := m) i < divider (m := m) j := by
  have e : (i.val : ℝ) < j.val := by exact_mod_cast h
  unfold divider
  linarith

theorem divider_inj : Injective (divider (m := m)) := by
  intro i j e
  rcases lt_trichotomy i j with a|a|a
  · exact absurd e (divider_lt a).ne
  · exact a
  · exact absurd e (divider_lt a).ne'

def band (i : Fin m) : Set ℝ :=
  {x | (0 < i.val → center i - x ≤ 1) ∧ (i.val + 1 < m → x - center i ≤ 1)}

def edge (i : Fin m) (x : ℝ) : Prop :=
  (0 < i.val ∧ center i - x = 1) ∨ (i.val + 1 < m ∧ x - center i = 1)

theorem closed_band (i : Fin m) : IsClosed (band i) := by
  have e : band i = (⋂ _ : 0 < i.val, {x : ℝ | center i - x ≤ 1}) ∩
      (⋂ _ : i.val + 1 < m, {x : ℝ | x - center i ≤ 1}) := by
    ext x
    simp [band]
  rw [e]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

theorem band_cover (hm : 0 < m) (x : ℝ) : ∃ i : Fin m, x ∈ band i := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ (fun j : Fin m => (x - center j)^2)
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  refine ⟨i,?_,?_⟩
  · intro l
    let j : Fin m := ⟨i.val-1,by omega⟩
    have a : (j.val : ℝ) + 1 = i.val := by exact_mod_cast Nat.sub_add_cancel l
    have c : center j = center i - 2 := by unfold center; linarith
    have v := h j (Finset.mem_univ _)
    rw [c] at v
    nlinarith
  · intro r
    let j : Fin m := ⟨i.val+1,r⟩
    have c : center j = center i + 2 := by simp [center,j]; ring
    have v := h j (Finset.mem_univ _)
    rw [c] at v
    nlinarith

theorem center_mem (i : Fin m) : center i ∈ band i := by
  simp [band]

theorem center_unique (h : center j ∈ band i) : j = i := by
  rcases lt_trichotomy i j with a|a|a
  · have k : i.val+1 < m := lt_of_le_of_lt a j.isLt
    linarith [h.2 k,center_mono a]
  · exact a.symm
  · have k : 0 < i.val := Nat.zero_lt_of_lt a
    linarith [h.1 k,center_mono a]

theorem edge_wall (h : edge i x) : wall m x := by
  rcases h with ⟨l,h⟩|⟨r,h⟩
  · let j : Fin (m-1) := ⟨i.val-1,by omega⟩
    have a : (j.val : ℝ) + 1 = i.val := by exact_mod_cast Nat.sub_add_cancel l
    exact ⟨j,by unfold divider; unfold center at h; linarith⟩
  · exact ⟨⟨i.val,by omega⟩,by unfold divider; unfold center at h; dsimp; linarith⟩

theorem wall_edge (hx : x ∈ band i) (h : wall m x) : edge i x := by
  obtain ⟨j,rfl⟩ := h
  by_cases h : j.val < i.val
  · have l : 0 < i.val := by omega
    have k : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    have v := hx.1 l
    left
    refine ⟨l,?_⟩
    unfold center divider at *
    linarith
  · have r : i.val + 1 < m := by omega
    have k : (i.val : ℝ) ≤ j.val := by exact_mod_cast le_of_not_gt h
    have v := hx.2 r
    right
    refine ⟨r,?_⟩
    unfold center divider at *
    linarith

theorem band_overlap (hx : x ∈ band i) (hy : x ∈ band j) (hne : i ≠ j) : edge i x := by
  rcases lt_or_gt_of_ne hne with a|a
  · have r : i.val + 1 < m := lt_of_le_of_lt a j.isLt
    have l : 0 < j.val := Nat.zero_lt_of_lt a
    exact Or.inr ⟨r,by linarith [center_mono a,hx.2 r,hy.1 l]⟩
  · have r : j.val + 1 < m := lt_of_le_of_lt a i.isLt
    have l : 0 < i.val := Nat.zero_lt_of_lt a
    exact Or.inl ⟨l,by linarith [center_mono a,hx.1 l,hy.2 r]⟩

theorem center_off_wall (i : Fin m) : ¬ wall m (center i) := by
  intro h
  have k := wall_edge (center_mem i) h
  simp [edge] at k

end Brunnian.Bouquet
