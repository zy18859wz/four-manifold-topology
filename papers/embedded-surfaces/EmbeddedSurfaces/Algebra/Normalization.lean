import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! The algebraic normalization in Niu, Corollary 2.2. -/

namespace EmbeddedSurfaces

open Group

variable {P G : Type*} [Group P] [Group G]

/-- Every element of the boundary image is a surface push-off times a meridian power. -/
theorem peripheral_factorization (ρ : P →* G) (μ : G)
    (hc : ∀ x, Commute (ρ x) μ) {q : G}
    (hq : q ∈ ρ.range ⊔ Subgroup.zpowers μ) :
    ∃ a : P, ∃ n : ℤ, q = ρ a * μ ^ n := by
  let b := ρ.noncommCoprod (zpowersHom G μ) (fun x n => (hc x).zpow_right n.toAdd)
  have h : ρ.range ⊔ Subgroup.zpowers μ ≤ b.range := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x, 1), by change ρ x * μ ^ (0 : ℤ) = ρ x; simp⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨(1, Multiplicative.ofAdd n), by change ρ 1 * μ ^ n = μ ^ n; simp⟩
  obtain ⟨⟨a, n⟩, hn⟩ := h hq
  exact ⟨a, n.toAdd, hn.symm⟩

/-- With the same based surface automorphism, an inner correction from the
surface image removes the exterior basepoint ambiguity and fixes the meridian.
The infinite order of the meridian class suffices. -/
theorem normalize_pushOff (ρ : P →* G) (μ q : G)
    (Φ : G ≃* G) (f : P ≃* P) (θ : P →* Multiplicative ℤ)
    (hμ : Φ μ = μ) (hc : ∀ x, Commute (ρ x) μ)
    (hq : q ∈ ρ.range ⊔ Subgroup.zpowers μ)
    (hρ : ρ.range ≤ commutator G)
    (horder : ∀ n : ℤ, Group.Abelianization.of μ ^ n = 1 → n = 0)
    (hnat : ∀ x, Φ (ρ x) = q * (ρ (f x) * μ ^ (θ x).toAdd) * q⁻¹) :
    θ = 1 ∧ ∃ a : P,
      let Ψ := Φ.trans (MulAut.conj (ρ a)⁻¹)
      Ψ μ = μ ∧ Ψ.toMonoidHom.comp ρ = ρ.comp f.toMonoidHom := by
  have ab (x : P) : Group.Abelianization.of (ρ x) = 1 := by
    have hx := hρ (show ρ x ∈ ρ.range from ⟨x, rfl⟩)
    rwa [← Group.Abelianization.ker_of] at hx
  have vanishes (x : P) : (θ x).toAdd = 0 := by
    apply horder
    have left : Group.Abelianization.of (Φ (ρ x)) = 1 := by
      change Group.Abelianization.of (Φ.toMonoidHom (ρ x)) = 1
      rw [← Group.Abelianization.map_of, ab, map_one]
    have eqn := congrArg Group.Abelianization.of (hnat x)
    simpa [left, ab, mul_comm, mul_left_comm] using eqn.symm
  refine ⟨MonoidHom.ext (fun x => congrArg Multiplicative.ofAdd (vanishes x)), ?_⟩
  obtain ⟨a, n, rfl⟩ := peripheral_factorization ρ μ hc hq
  refine ⟨a, ?_, ?_⟩
  · change (ρ a)⁻¹ * Φ μ * ((ρ a)⁻¹)⁻¹ = μ
    rw [hμ, (hc a).inv_left.eq]
    simp [mul_assoc]
  · ext x
    change (ρ a)⁻¹ * Φ (ρ x) * ((ρ a)⁻¹)⁻¹ = ρ (f x)
    rw [hnat x, vanishes, zpow_zero, mul_one, mul_inv_rev]
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc, ((hc (f x)).zpow_right n).symm.eq]
    simp [mul_assoc]

end EmbeddedSurfaces
