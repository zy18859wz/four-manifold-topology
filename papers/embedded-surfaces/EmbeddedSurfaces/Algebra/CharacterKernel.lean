import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Int.Cast.Lemmas

/-! Generating a character kernel from vertex kernels sharing a primitive lift. -/

namespace EmbeddedSurfaces

variable {H : Type*} [Group H]

/-- If two subgroups generate and share an element of character one, their
character kernels generate the whole character kernel. -/
theorem kernel_generated (χ : H →* Multiplicative ℤ) (m : H)
    (hpos : χ m = Multiplicative.ofAdd 1) (A B : Subgroup H)
    (ha : m ∈ A) (hb : m ∈ B) (ht : A ⊔ B = ⊤) :
    (A ⊓ χ.ker) ⊔ (B ⊓ χ.ker) = χ.ker := by
  let N := χ.ker
  let S := (A ⊓ N) ⊔ (B ⊓ N)
  let Z := Subgroup.zpowers m
  have hSN : S ≤ N := sup_le inf_le_right inf_le_right
  have hn : m ∈ Subgroup.normalizer (N : Set H) := by
    rw [Subgroup.normalizer_eq_top]; trivial
  have hZS : Z ≤ Subgroup.normalizer (S : Set H) := by
    apply Subgroup.zpowers_le.mpr
    apply Subgroup.inf_normalizer_le_normalizer_sup
    exact ⟨Subgroup.inf_normalizer_le_normalizer_inf ⟨A.le_normalizer ha, hn⟩,
      Subgroup.inf_normalizer_le_normalizer_inf ⟨B.le_normalizer hb, hn⟩⟩
  have decompose (C : Subgroup H) (hm : m ∈ C) (hC : C ⊓ N ≤ S) : C ≤ S ⊔ Z := by
    intro g hg
    let n := (χ g).toAdd
    have hk : g * m ^ (-n) ∈ N := by
      change χ _ = 1
      apply (show Function.Injective (@Multiplicative.toAdd ℤ) from fun _ _ h => h)
      simp [n, hpos]
    have hs := hC (show g * m ^ (-n) ∈ C ⊓ N from ⟨C.mul_mem hg (C.zpow_mem hm _), hk⟩)
    have both := Subgroup.mul_mem_sup hs (Subgroup.zpow_mem_zpowers m n)
    simpa [mul_assoc] using both
  have hSZ : S ⊔ Z = ⊤ := top_unique (ht ▸ sup_le
    (decompose A ha le_sup_left) (decompose B hb le_sup_right))
  apply le_antisymm hSN
  intro g hg
  have hmem : g ∈ (↑(S ⊔ Z) : Set H) := hSZ ▸ Subgroup.mem_top g
  rw [Subgroup.coe_mul_of_right_le_normalizer_left S Z hZS] at hmem
  obtain ⟨k, hk, _, ⟨n, rfl⟩, rfl⟩ := hmem
  have hχk : χ k = 1 := hSN hk
  change χ (k * m ^ n) = 1 at hg
  have hz := congrArg Multiplicative.toAdd hg
  simp [hpos, hχk] at hz
  simpa [hz] using hk

end EmbeddedSurfaces
