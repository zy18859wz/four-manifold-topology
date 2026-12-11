import SurfaceConcordance.Band
import SurfaceConcordance.DoubleLocus

/-! Compare the explicit annular calculation with the paper's unordered
deleted-square quotient. In angular coordinates the forgetting map doubles
the angle around the target circle. -/

namespace SurfaceConcordance.Band

noncomputable section

theorem doubleAngle_eq_iff (x y : UnitAddCircle) :
    (2 : ℕ) • x = 2 • y ↔ y = x ∨ y = x + half := by
  constructor
  · intro h
    have hz : (2 : ℕ) • (y - x) = 0 := by rw [nsmul_sub, h, sub_self]
    obtain ⟨m,hm,hh⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (by decide : 0 < 2)).mp hz
    have hc : m = 0 ∨ m = 1 := by omega
    rcases hc with rfl | rfl
    · left
      apply sub_eq_zero.mp
      simpa using hh.symm
    · right
      have hd : y - x = half := by simpa [half] using hh.symm
      exact (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  · rintro (rfl | rfl)
    · rfl
    · simp [two_nsmul, half_add_half]

theorem doubleAngle_surjective : Function.Surjective (fun x : UnitAddCircle => (2 : ℕ) • x) := by
  intro y
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((r / 2 : ℝ) : UnitAddCircle),?_⟩
  change (2 : ℕ) • ((r / 2 : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
  rw [two_nsmul, ← AddCircle.coe_add]
  congr 1
  ring

abbrev criticalSlice (χ : ℝ → ℝ) (r ε : ℝ) := project ∘ liftMove χ r ε (1 / 2)

variable {χ : ℝ → ℝ} (evenχ : ∀ s, χ (-s) = χ s) (atZero : χ 0 = 1)
  {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)

/-- The local ordered circle as the same ordered-double type used for arbitrary tracks. -/
def orderedParam : UnitAddCircle ≃ₜ OrderedDouble (criticalSlice χ r ε) :=
  orderedCircle evenχ atZero hr he

local notation "e" => orderedParam evenχ atZero hr he

theorem orderedParam_swap (x : UnitAddCircle) : e (x + half) = (e x).swap :=
  Subtype.ext (orderedCircle_swap evenχ atZero hr he x)

theorem param_forget_eq_iff (x y : UnitAddCircle) :
    forgetOrder (e x) = forgetOrder (e y) ↔ (2 : ℕ) • x = 2 • y := by
  rw [forgetOrder_eq_iff, ← orderedParam_swap, (e).injective.eq_iff,
    (e).injective.eq_iff, doubleAngle_eq_iff]
  exact or_congr eq_comm eq_comm

/-- The angle of an unordered double point is twice the angle of either ordering. -/
def unorderedAngle : UnorderedDouble (criticalSlice χ r ε) → UnitAddCircle :=
  Quotient.lift (fun p => (2 : ℕ) • (e).symm p) (by
    intro p q hpq
    apply (param_forget_eq_iff evenχ atZero hr he _ _).mp
    rw [(e).apply_symm_apply, (e).apply_symm_apply]
    exact Quotient.sound hpq)

theorem unorderedAngle_forget (x : UnitAddCircle) :
    unorderedAngle evenχ atZero hr he (forgetOrder (e x)) = 2 • x := by
  change (2 : ℕ) • (e).symm (e x) = _
  rw [(e).symm_apply_apply]

/-- Homeomorphism of the actual unordered-double quotient of the local exceptional
slice with the angular circle. -/
def unorderedCircle : UnorderedDouble (criticalSlice χ r ε) ≃ₜ UnitAddCircle := by
  let u := unorderedAngle evenχ atZero hr he
  have hu : Function.Bijective u := by
    constructor
    · intro p q
      induction p using Quotient.inductionOn with | _ p =>
        induction q using Quotient.inductionOn with | _ q =>
          obtain ⟨x,rfl⟩ := (e).surjective p
          obtain ⟨y,rfl⟩ := (e).surjective q
          change unorderedAngle _ _ _ _ (forgetOrder (e x)) =
            unorderedAngle _ _ _ _ (forgetOrder (e y)) → forgetOrder (e x) = forgetOrder (e y)
          rw [unorderedAngle_forget, unorderedAngle_forget]
          exact (param_forget_eq_iff evenχ atZero hr he x y).mpr
    · intro y
      obtain ⟨x,rfl⟩ := doubleAngle_surjective y
      exact ⟨forgetOrder (e x), unorderedAngle_forget evenχ atZero hr he x⟩
  letI : CompactSpace (OrderedDouble (criticalSlice χ r ε)) := (e).compactSpace
  letI : CompactSpace (UnorderedDouble (criticalSlice χ r ε)) := Quotient.compactSpace
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u hu)
  exact continuous_quot_lift _ ((e).symm.continuous.const_smul (2 : ℕ))

end
end SurfaceConcordance.Band
