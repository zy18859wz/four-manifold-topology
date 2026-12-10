import EmbeddedSurfaces.Surface.LabelBands

/-! The disk-exchange symmetry of the three-band rotation system. This is
the genus-one cut surface occurring when the closed surface has genus two. -/
namespace EmbeddedSurfaces.LabelBands

/-- Exchange the two disks while fixing each individual band label. -/
def swapDisks (h : ℕ) : Equiv.Perm (Dart h) where
  toFun := reverse h
  invFun := reverse h
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> rfl

theorem swapDisks_ne_one (h : ℕ) : swapDisks h ≠ 1 := by
  intro e
  have f := congrArg (fun k : Equiv.Perm (Dart h) => (k (false,0)).1) e
  exact Bool.noConfusion f

/-- At h=1, advancing one band and going back two bands induce the same
rotation. Thus disk exchange is a nonidentity oriented ribbon automorphism. -/
theorem three_band_symmetry :
    ∃ p : Equiv.Perm (Dart 1), p ≠ 1 ∧
      (∀ d, (p d).2 = d.2) ∧
      (∀ d, p (reverse 1 d) = reverse 1 (p d)) ∧
      ∀ d, p (rotate 1 d) = rotate 1 (p d) := by
  refine ⟨swapDisks 1, swapDisks_ne_one 1, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨b,i⟩
  have shift : i+1=i-2 := by
    have e : (1 : Label 1) = -2 := by decide
    simpa only [sub_eq_add_neg] using congrArg (i+·) e
  cases b
  · exact congrArg (fun j => (true,j)) shift
  · exact congrArg (fun j => (false,j)) shift.symm

#print axioms three_band_symmetry
end EmbeddedSurfaces.LabelBands
