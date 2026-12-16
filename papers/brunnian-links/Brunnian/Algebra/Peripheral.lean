module

public import Brunnian.Algebra.Integral
public import Brunnian.Geometry.Surgery

/-!
# Integral bases from a normally generating family

Normal generation ensures spanning after abelianization. Individual
integral characters that annihilate the other generators give linear
independence. This does not require freeness of the original group.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Subgroup

variable {ι G : Type} [Group G] {x : ι → G}

def DualCharacters (x : ι → G) : Prop :=
  ∀ i, ∃ χ : G →* Zed, χ (x i) = zGen ∧ ∀ j, j ≠ i → χ (x j) = 1

theorem abelianization_spans (h : normalClosure (range x) = ⊤) :
    Surjective (Group.Abelianization.map (FreeGroup.lift x)) := by
  let p := Group.Abelianization.map (FreeGroup.lift x)
  have hh : normalClosure (range x) ≤ p.range.comap Group.Abelianization.of := by
    apply normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    refine ⟨Group.Abelianization.of (FreeGroup.of i),?_⟩
    simp [p]
  rw [h] at hh
  intro y
  obtain ⟨z,rfl⟩ := Group.Abelianization.surjective_of _ y
  exact hh (show z ∈ (⊤ : Subgroup G) from trivial)

theorem DualCharacters.independent (h : DualCharacters x) :
    Injective (Group.Abelianization.map (FreeGroup.lift x)) := by
  let p := Group.Abelianization.map (FreeGroup.lift x)
  intro a b hab
  change p a = p b at hab
  change (Additive.ofMul a : FreeAbelianGroup ι) = Additive.ofMul b
  apply (FreeAbelianGroup.equivFinsupp ι).injective
  apply Finsupp.ext
  intro i
  obtain ⟨χ,hi,hj⟩ := h i
  let c := Group.Abelianization.lift χ
  have eq : FreeAbelianGroup.coeff i = MonoidHom.toAdditiveLeft (c.comp p) := by
    ext j
    change _ = (c (p (Group.Abelianization.of (FreeGroup.of j)))).toAdd
    simp only [p,c,Group.Abelianization.map_of,FreeGroup.lift_apply_of,
      Group.Abelianization.lift_apply_of]
    by_cases he : i = j
    · subst j
      rw [FreeAbelianGroup.coeff_of_self,hi]
      rfl
    · rw [FreeAbelianGroup.coeff_of_of_ne he,hj j (Ne.symm he)]
      rfl
  change FreeAbelianGroup.coeff i (Additive.ofMul a) =
    FreeAbelianGroup.coeff i (Additive.ofMul b)
  rw [eq]
  exact congrArg (fun z => (c z).toAdd) hab

theorem abelianization_basis (h : normalClosure (range x) = ⊤) (d : DualCharacters x) :
    ∃ e : Group.Abelianization (FreeGroup ι) ≃* Group.Abelianization G,
      ∀ i, e (Group.Abelianization.of (FreeGroup.of i)) = Group.Abelianization.of (x i) := by
  refine ⟨MulEquiv.ofBijective _ ⟨d.independent,abelianization_spans h⟩,fun i => ?_⟩
  change Group.Abelianization.map (FreeGroup.lift x)
    (Group.Abelianization.of (FreeGroup.of i)) = _
  simp

end Brunnian
