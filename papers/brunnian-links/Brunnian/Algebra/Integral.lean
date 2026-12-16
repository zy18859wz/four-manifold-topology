module

public import Brunnian.Algebra.Words
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Integral separation on first homology

A primitive integral class `u` admits an integral linear functional `l` with
`l u = 1`. On any specified finite set, an integral perturbation vanishing
on `u` can be chosen to detect every element outside the span of `u`.
This is the discrete version of the hyperplane argument in Theorem 4.4.
-/

@[expose] public section

noncomputable section

namespace Brunnian

variable {α : Type*}

/-- A single integral functional detects all nonzero members of a finite set.
When a new coordinate is used, each previous vector excludes at most one
integer coefficient. -/
theorem exists_detecting_form (s : Finset (FreeAbelianGroup α)) :
    ∃ f : FreeAbelianGroup α →+ ℤ, ∀ x ∈ s, f x = 0 → x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases ha : a = 0
    · refine ⟨f, fun x hx h => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hf x hx h
    obtain ⟨j, hj⟩ := FreeAbelianGroup.nonempty_support_iff.mpr ha
    let g := FreeAbelianGroup.coeff j
    have hga : g a ≠ 0 := (FreeAbelianGroup.mem_support_iff _ _).mp hj
    obtain ⟨n, hn⟩ := ((insert a s).image (fun x => -(f x) / g x)).exists_notMem
    refine ⟨f + n • g, ?_⟩
    intro x hx h
    change f x + n • g x = 0 at h
    simp only [zsmul_eq_mul, Int.cast_id] at h
    by_cases hxg : g x = 0
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hga hxg).elim
      · exact hf x hx (by simpa [hxg] using h)
    apply False.elim
    apply hn
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    rw [show -(f x) = n * g x by omega]
    exact Int.mul_ediv_cancel _ hxg

/-- The image of an element of a free basis admits a splitting on abelianization.
This uses only the designated basis element. The splitting alone will be used
in the affine obstruction. -/
theorem axis_split_of_primitive {y : FreeGroup α}
    (hy : ∃ a : MulAut (FreeGroup α), ∃ i, a (FreeGroup.of i) = y) :
    ∃ l : FreeAbelianGroup α →+ ℤ, l (Additive.ofMul (Group.Abelianization.of y)) = 1 := by
  obtain ⟨a, i, rfl⟩ := hy
  let χ := (FreeGroup.lift (fun _ : α => Multiplicative.ofAdd (1 : ℤ))).comp a.symm.toMonoidHom
  refine ⟨MonoidHom.toAdditiveLeft (Group.Abelianization.lift χ), ?_⟩
  change (Group.Abelianization.lift χ
    (Group.Abelianization.of (a (FreeGroup.of i)))).toAdd = 1
  simp [χ]

/-- Arrange that the only basis elements potentially in the kernel of the
perturbation are those agreeing with `u` up to sign. -/
theorem exists_axis_perturbation [Fintype α] (u : FreeAbelianGroup α)
    (l : FreeAbelianGroup α →+ ℤ) (hu : l u = 1) :
    ∃ t : FreeAbelianGroup α →+ ℤ, t u = 0 ∧
      ∀ i, t (FreeAbelianGroup.of i) = 0 →
        u = FreeAbelianGroup.of i ∨ u = -FreeAbelianGroup.of i := by
  classical
  let r : FreeAbelianGroup α →+ FreeAbelianGroup α :=
    { toFun := fun x => x - l x • u
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul, sub_add_sub_comm] }
  obtain ⟨f, hf⟩ := exists_detecting_form
    (Finset.univ.image fun i : α => r (FreeAbelianGroup.of i))
  refine ⟨f.comp r, by simp [r, hu], ?_⟩
  intro i hi
  have hr : r (FreeAbelianGroup.of i) = 0 :=
    hf _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hi
  have he : FreeAbelianGroup.of i = l (FreeAbelianGroup.of i) • u := sub_eq_zero.mp hr
  let ε := FreeAbelianGroup.lift (fun _ : α => (1 : ℤ))
  have hunit : l (FreeAbelianGroup.of i) * ε u = 1 := by
    simpa [ε, map_zsmul, zsmul_eq_mul] using congrArg ε he.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with hpos | hneg
  · left
    simpa [hpos] using he.symm
  · right
    simpa [hneg] using congrArg Neg.neg he.symm

end Brunnian
