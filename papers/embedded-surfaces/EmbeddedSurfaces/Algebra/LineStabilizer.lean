import EmbeddedSurfaces.Algebra.PrimitiveKernel
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup

/-! # The pointwise and setwise stabilizers of a line

Lemma 6.4 of Niu v2 is proved for an arbitrary subset of an arbitrary
group action. Under its kernel and character hypotheses, the setwise
stabilizer centralizes the positive meridian and no nonidentity permutation
of order two occurs in its action on the subset. A line in a tree is a
particular subset of the vertices to which the result applies.
-/

namespace EmbeddedSurfaces.LineStabilizer
open scoped Pointwise

/-- A primitive integral character distinguishes every power of the
kernel generator. In particular conjugation by any domain element
fixes the generator. -/
theorem commute_generator {S D : Type*} [Group S] [Group D]
    (r : S →* D) (χ : S →* Multiplicative ℤ) (μ : S)
    (hker : r.ker = Subgroup.zpowers μ) (hpos : χ μ = Multiplicative.ofAdd 1)
    (g : S) : Commute g μ := by
  have hμ : μ ∈ r.ker := hker ▸ Subgroup.mem_zpowers μ
  have h := (inferInstance : r.ker.Normal).conj_mem μ hμ g
  rw [hker] at h
  obtain ⟨n, hn⟩ := h
  have he := congrArg χ hn
  rw [map_zpow, map_mul, map_mul, map_inv, hpos] at he
  have hn' : n = 1 := by
    simpa using congrArg Multiplicative.toAdd he
  have hg : μ = g * μ * g⁻¹ := by simpa [hn'] using hn
  exact (show g * μ = μ * g by simpa [mul_assoc] using congrArg (· * g) hg.symm)

variable {G X : Type*} [Group G] [MulAction G X] (L : Set X)

/-- Restriction of the action to the subset being stabilized. -/
def restriction : MulAction.stabilizer G L →* Equiv.Perm L :=
  MulAction.toPermHom (MulAction.stabilizer G L) L

theorem restriction_kernel :
    (restriction (G := G) L).ker =
      (fixingSubgroup G L).comap (MulAction.stabilizer G L).subtype := by
  ext g
  constructor
  · intro hg
    apply (mem_fixingSubgroup_iff G).mpr
    intro x hx
    exact congrArg Subtype.val (Equiv.congr_fun (show restriction L g = 1 from hg) ⟨x,hx⟩)
  · intro hg
    apply Equiv.ext
    intro x
    exact Subtype.ext <| (mem_fixingSubgroup_iff G).mp hg x x.property

/-- The assumption on two-torsion is enough for the reflection obstruction.
The statement uses the pointwise stabilizer in the full acting group. -/
theorem reflection_exclusion (μ : G) (χ : G →* Multiplicative ℤ)
    (hpos : χ μ = Multiplicative.ofAdd 1) (hfix : fixingSubgroup G L = Subgroup.zpowers μ)
    (htf : ∀ x : G, x ^ 2 = 1 → x = 1) :
    MulAction.stabilizer G L ≤ Subgroup.centralizer ({μ} : Set G) ∧
    ∀ g ∈ MulAction.stabilizer G L, g ^ 2 ∈ fixingSubgroup G L → g ∈ fixingSubgroup G L := by
  let S := MulAction.stabilizer G L
  let r := restriction (G := G) L
  have hμ : μ ∈ fixingSubgroup G L := hfix ▸ Subgroup.mem_zpowers μ
  let m : S := ⟨μ, MulAction.fixingSubgroup_le_stabilizer G L hμ⟩
  let φ := χ.comp S.subtype
  have hker : r.ker = Subgroup.zpowers m := by
    rw [show r.ker = _ from restriction_kernel L, hfix]
    ext g
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, Subtype.ext hn⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
  constructor
  · intro g hg
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (commute_generator r φ m hker hpos ⟨g,hg⟩).eq)
  · intro g hg hsq
    let t : S := ⟨g,hg⟩
    have hsq' : t ^ 2 ∈ r.ker := by
      rw [show r.ker = _ from restriction_kernel L]
      exact hsq
    have ht := PrimitiveKernel.no_involutions r φ m hker hpos
      (fun x hx => Subtype.ext (htf _ (congrArg Subtype.val hx))) t
      (show (r t) ^ 2 = 1 by rw [← map_pow]; exact hsq')
    have ht' : t ∈ r.ker := ht
    rw [show r.ker = _ from restriction_kernel L] at ht'
    exact ht'

/-- A reflection in integer coordinates on the vertices of a line acts
by n ↦ k − n. This covers reflections centered at vertices and at edge
midpoints without requiring a choice of origin for the reflection. -/
theorem no_integer_line_reflection (v : ℤ → X) (hv : Function.Injective v)
    (μ : G) (χ : G →* Multiplicative ℤ) (hpos : χ μ = Multiplicative.ofAdd 1)
    (hfix : fixingSubgroup G (Set.range v) = Subgroup.zpowers μ)
    (htf : ∀ x : G, x ^ 2 = 1 → x = 1) (g : G) (k : ℤ) :
    ¬∀ n, g • v n = v (k - n) := by
  intro reflects
  have hstab : g ∈ MulAction.stabilizer G (Set.range v) := by
    apply MulAction.mem_stabilizer_iff.mpr
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨n,rfl⟩,rfl⟩
      exact ⟨_, (reflects n).symm⟩
    · rintro _ ⟨n,rfl⟩
      exact ⟨v (k-n), ⟨_,rfl⟩, by simp [reflects]⟩
  have hsq : g ^ 2 ∈ fixingSubgroup G (Set.range v) := by
    apply (mem_fixingSubgroup_iff G).mpr
    rintro _ ⟨n,rfl⟩
    simp [sq, mul_smul, reflects]
  have fixed := (mem_fixingSubgroup_iff G).mp
    ((reflection_exclusion (Set.range v) μ χ hpos hfix htf).2 g hstab hsq)
  have eqn (n : ℤ) : k - n = n :=
    hv ((reflects n).symm.trans (fixed _ ⟨n,rfl⟩))
  have := eqn 0
  have := eqn 1
  omega

end EmbeddedSurfaces.LineStabilizer
