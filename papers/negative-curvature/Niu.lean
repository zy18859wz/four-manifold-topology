module

public import Mathlib

@[expose] public section

/-! Detector algebra for mapping class groups of negatively curved four-manifolds.
The geometric maps are parameters. Groups in the homology part are small
so that their universes match the coefficient ring ℚ in Mathlib's Rep API. -/

noncomputable section
open TensorProduct
namespace Niu

abbrev Coeff := ℕ →₀ ℤ
abbrev A := Multiplicative Coeff

section Detector

variable {D S T B : Type*} [Group D] [Group S] [Group T] [CommGroup B]

/-- A detector into a commutative group separates points already in the
abelianization. No surjectivity or splitting is required. -/
theorem separated (p : D →* S) (f : S →* B) (h : Function.Injective (f.comp p)) :
    Function.Injective (Group.Abelianization.of.comp p) := by
  intro x y e
  apply h
  change f (p x) = f (p y)
  rw [← Group.Abelianization.lift_apply_of f, ← Group.Abelianization.lift_apply_of f (p y)]
  exact congrArg (Group.Abelianization.lift f) e

theorem detector (i : D →* S) (u : S →* T) (L : T →* B) (j : D →* B)
    (hj : Function.Injective j) (he : j = L.comp (u.comp i)) :
    Function.Injective i ∧ Function.Injective (u.comp i) ∧
    Function.Injective (Group.Abelianization.of.comp i) ∧
    Function.Injective (Group.Abelianization.of.comp (u.comp i)) := by
  subst j
  exact ⟨fun _ _ h => hj (congrArg (L.comp u) h), fun _ _ h => hj (congrArg L h),
    separated i (L.comp u) hj, separated (u.comp i) L hj⟩

end Detector

abbrev Ab (G : Type) [Group G] := Additive (Group.Abelianization G)
abbrev RatAb (G : Type) [Group G] := ℚ ⊗[ℤ] Ab G
abbrev HOne (G : Type) [Group G] := ↥(groupHomology.H1 (Rep.trivial ℚ G ℚ))

section Rational

variable {G : Type} [Group G]

/-- Forget the multiplicative tag on the source and tag the target additively. -/
def integral (p : A →* G) : Coeff →ₗ[ℤ] Ab G :=
  (MonoidHom.toAdditiveRight (Group.Abelianization.of.comp p)).toIntLinearMap

def rational (p : A →* G) : ℚ ⊗[ℤ] Coeff →ₗ[ℚ] RatAb G :=
  (integral p).baseChange ℚ

theorem rational_injective (p : A →* G)
    (hp : Function.Injective (Group.Abelianization.of.comp p)) :
    Function.Injective (rational p) := by
  have hi : Function.Injective (integral p) := by
    intro x y h
    exact Multiplicative.ofAdd.injective (hp (congrArg Additive.toMul h))
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) (integral p) hi

def basisQ : Module.Basis ℕ ℚ (ℚ ⊗[ℤ] Coeff) :=
  (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)).baseChange ℚ

theorem independent (p : A →* G)
    (hp : Function.Injective (Group.Abelianization.of.comp p)) :
    LinearIndependent ℚ (rational p ∘ basisQ) :=
  basisQ.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (rational_injective p hp))

theorem infinite_ratAb (p : A →* G)
    (hp : Function.Injective (Group.Abelianization.of.comp p)) :
    ¬ FiniteDimensional ℚ (RatAb G) := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite _ (independent p hp)

/-- Swap factors and invert Mathlib's low-degree isomorphism.
An additive map between rational vector spaces is ℚ-linear. -/
def bridge (G : Type) [Group G] : RatAb G ≃ₗ[ℚ] HOne G :=
  let e : RatAb G ≃+ HOne G :=
    (TensorProduct.comm ℤ ℚ (Ab G)).toAddEquiv.trans
      (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℚ G ℚ)).symm
  LinearEquiv.ofBijective e.toAddMonoidHom.toRatLinearMap e.bijective

theorem independent_H1 (p : A →* G)
    (hp : Function.Injective (Group.Abelianization.of.comp p)) :
    LinearIndependent ℚ (bridge G ∘ rational p ∘ basisQ) :=
  (independent p hp).map' (bridge G).toLinearMap (LinearMap.ker_eq_bot.mpr (bridge G).injective)

theorem infinite_H1 (p : A →* G)
    (hp : Function.Injective (Group.Abelianization.of.comp p)) :
    ¬ FiniteDimensional ℚ (HOne G) := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite _ (independent_H1 p hp)

theorem not_fg (p : A →* G)
    (hp : Function.Injective (Group.Abelianization.of.comp p)) : ¬ Group.FG G := by
  intro h
  have := Group.fg_of_surjective (Group.Abelianization.surjective_of G)
  have : Module.Finite ℤ (Ab G) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact infinite_ratAb p hp (by unfold RatAb; infer_instance)

theorem conclusions {S T B : Type} [Group S] [Group T] [CommGroup B]
    (i : A →* S) (u : S →* T) (L : T →* B) (j : A →* B)
    (hj : Function.Injective j) (he : j = L.comp (u.comp i)) :
    (¬ FiniteDimensional ℚ (HOne S)) ∧ (¬ FiniteDimensional ℚ (HOne T)) ∧
    (¬ Group.FG S) ∧ (¬ Group.FG T) := by
  obtain ⟨_, _, hs, ht⟩ := detector i u L j hj he
  exact ⟨infinite_H1 i hs, infinite_H1 (u.comp i) ht, not_fg i hs, not_fg (u.comp i) ht⟩

end Rational

/-- Finite image of the action suffices for the finite-index step. -/
theorem ambient_not_fg {P O : Type*} [Group P] [Group O] (f : P →* O)
    [Finite f.range] (h : ¬ Group.FG f.ker) : ¬ Group.FG P := by
  intro hP
  have := Subgroup.finiteIndex_ker f
  exact h (Subgroup.fg_of_index_ne_zero f.ker)

section Stabilizer
variable {G : Type*} [Group G] (H : Subgroup G)

/-- Pointwise form of malnormality. -/
def Malnormal : Prop :=
  ∀ x z : G, z ∈ H → z ≠ 1 → x * z * x⁻¹ ∈ H → x ∈ H

theorem normalizer_eq (hm : Malnormal H) (hn : H ≠ ⊥) :
    Subgroup.normalizer (H : Set G) = H := by
  obtain ⟨z, hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  refine le_antisymm (fun x hx => ?_) Subgroup.le_normalizer
  exact hm x z z.property (fun e => hz (Subtype.ext e))
    ((Subgroup.mem_normalizer_iff.mp hx z).mp z.property)

theorem center_eq_bot (hm : Malnormal H) (hn : H ≠ ⊥) (hp : H ≠ ⊤) :
    Subgroup.center G = ⊥ := by
  refine le_bot_iff.mp ?_
  intro z hz
  rw [Subgroup.mem_bot]
  by_contra hne
  have hzh : z ∈ H := by
    rw [← normalizer_eq H hm hn]
    exact Subgroup.center_le_normalizer _ hz
  apply hp
  apply top_unique
  intro x _
  apply hm x z hzh hne
  rw [Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right]
  exact hzh

end Stabilizer
end Niu
