import SurfaceConcordance.SignedTarget

/-! Splitting the height-zero terms into their self-dual and remaining
parts. This argument uses the integral quotient, including its relation
killing the identity point. -/
noncomputable section
namespace SurfaceConcordance.SignedTarget
open scoped Classical
variable {G : Type*} [Group G] (H : Subgroup G)

def visible (D : Label H) : ObstructionVector H :=
  if h : reverseLabel H D = D ∧ D ≠ label H 1 then Finsupp.single ⟨D,h⟩ 1 else 0

theorem visible_apply (D : Label H) (d : Coordinate H) :
    visible H D d = if D = d.val then 1 else 0 := by
  by_cases he : D = d.val
  · subst D
    simp [visible,d.property.1,d.property.2]
  · rw [if_neg he,visible]
    split
    · rename_i hd
      exact Finsupp.single_eq_of_ne (show d ≠ ⟨D,hd⟩ from fun e => he (congrArg Subtype.val e).symm)
    · rfl

theorem visible_reverse (D : Label H) : visible H (reverseLabel H D) = visible H D := by
  ext c
  rw [visible_apply,visible_apply]
  have e : reverseLabel H D = c.val ↔ D = c.val :=
    ⟨fun h => by rw [← reverseLabel_reverseLabel H D,h,c.property.1],
      fun h => by rw [h,c.property.1]⟩
  simp only [e]

theorem iota_visible (D : Label H) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    iota H (visible H D) =
      if reverseLabel H D = D then a • basisClass H (D,0) else 0 := by
  by_cases hd : reverseLabel H D = D
  · rw [if_pos hd]
    by_cases hi : D = label H 1
    · subst D
      rw [show (label H 1,(0:ℤ)) = unitIndex H from rfl,basisClass_unit,smul_zero]
      simp [visible]
    · let c : Coordinate H := ⟨D,hd,hi⟩
      have e : visible H D = Finsupp.single c (Int.cast (1:ℤ)) := by
        simp [visible,hd,hi,c]
      rw [e,iota_single_int]
      change basisClass H (D,0) = a • basisClass H (D,0)
      rcases ha with rfl | rfl
      · rw [one_smul]
      · rw [neg_smul,one_smul]
        have h := basisClass_reverse H (D,0)
        simpa [reverse,hd] using h
  · simp [visible,hd]

/-- No cancellation of a non-self-dual label is used in this splitting. -/
theorem split_term (D : Label H) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    a • basisClass H (D,0) = iota H (visible H D) +
      (if reverseLabel H D = D then 0 else a • basisClass H (D,0)) := by
  rw [iota_visible H D a ha]
  split <;> simp

end SurfaceConcordance.SignedTarget
