module

public import Brunnian.Partner.Glue

/-!
# Two overlapping groupings of three product balls

The outer balls have radius 1/2 and centers at ±1/4. Their respective
pairs of radius 1/8 agree as parametrized balls in the common middle slot.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

def groupL := fiberBall (-(1/4)) (1/2)
def groupR := fiberBall (1/4) (1/2)
def slot1 := fiberBall (-(1/2)) (1/8)
def slot2 := fiberBall 0 (1/8)
def slot3 := fiberBall (1/2) (1/8)

theorem first_ball : groupL ∘ leftHole = slot1 := by
  rw [groupL, leftHole, fiberBall_comp, slot1]; norm_num

theorem middle_left : groupL ∘ rightHole = slot2 := by
  rw [groupL, rightHole, fiberBall_comp, slot2]; norm_num

theorem middle_right : groupR ∘ leftHole = slot2 := by
  rw [groupR, leftHole, fiberBall_comp, slot2]; norm_num

theorem last_ball : groupR ∘ rightHole = slot3 := by
  rw [groupR, rightHole, fiberBall_comp, slot3]; norm_num

theorem groupL_emb (std : HandleFacts) : IsEmb groupL handle (int4 handle) :=
  fiberBall_inside std (by norm_num) (by norm_num)

theorem groupR_emb (std : HandleFacts) : IsEmb groupR handle (int4 handle) :=
  fiberBall_inside std (by norm_num) (by norm_num)

theorem slot1_emb (std : HandleFacts) : IsEmb slot1 handle (int4 handle) :=
  fiberBall_inside std (by norm_num) (by norm_num)

theorem first_disjoint : Disjoint (slot1 '' handle) (groupR '' handle) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h := congrFun he 2
  norm_num [slot1, groupR, fiberBall] at h
  linarith [(abs_le.mp (ball_coord hx)).2, (abs_le.mp (ball_coord hy)).1]

theorem last_disjoint : Disjoint (groupL '' handle) (slot3 '' handle) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h := congrFun he 2
  norm_num [groupL, slot3, fiberBall] at h
  linarith [(abs_le.mp (ball_coord hx)).2, (abs_le.mp (ball_coord hy)).1]

/-- The shell of the left grouping misses all three open holes. -/
theorem groupL_shell (std : HandleFacts) {x : V} (hx : x ∈ pairShell) :
    groupL x ∉ slot1 '' int4 handle ∧ groupL x ∉ slot2 '' int4 handle ∧
      groupL x ∉ slot3 '' int4 handle := by
  have h := (groupL_emb std).inj
  rw [← first_ball, ← middle_left, image_comp, image_comp]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy, he⟩
    have hy' := (emb_region (leftHole_emb std)).maps.image_subset (image_mono inside_subset hy)
    exact hx.2 (Or.inl (h hy' hx.1 he ▸ hy))
  · rintro ⟨y, hy, he⟩
    have hy' := (emb_region (rightHole_emb std)).maps.image_subset (image_mono inside_subset hy)
    exact hx.2 (Or.inr (h hy' hx.1 he ▸ hy))
  · exact fun p => disjoint_left.mp last_disjoint ⟨x, hx.1, rfl⟩ (image_mono inside_subset p)

/-- Consequently the left shell lies in the domain of the insertion. -/
theorem groupL_domain (std : HandleFacts) :
    MapsTo groupL pairShell ((handle \ groupR '' int4 handle) ∪ groupR '' pairShell) := by
  intro x hx
  by_cases h : groupL x ∈ groupR '' int4 handle
  · obtain ⟨y, hy, he⟩ := h
    refine Or.inr ⟨y, ⟨inside_subset hy, ?_⟩, he⟩
    rintro (⟨z, hz, eq⟩ | ⟨z, hz, eq⟩)
    · apply (groupL_shell std hx).2.1
      rw [← middle_right]
      exact ⟨z, hz, (congrArg groupR eq).trans he⟩
    · apply (groupL_shell std hx).2.2
      rw [← last_ball]
      exact ⟨z, hz, (congrArg groupR eq).trans he⟩
  · exact Or.inl ⟨(emb_region (groupL_emb std)).maps hx.1, h⟩

end Brunnian.Partner

