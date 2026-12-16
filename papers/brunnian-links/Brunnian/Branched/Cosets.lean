module

public import Brunnian.Branched.ClassPaths
public import Brunnian.Branched.Arbitrary
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Connected covers with a prescribed subgroup

The discrete coset action is transitive and its marked stabilizer is
the prescribed subgroup, without any normality or finite index condition.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open CategoryTheory Function Set

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (N : Neighborhoods X) (b : X)

def Neighborhoods.fiberEquiv (F : Type) [TopologicalSpace F] [DiscreteTopology F]
    [MulAction (FundamentalGroup X b) F] (x : X) :
    F ≃ ↥(N.projection b F ⁻¹' {x}) where
  toFun := fun q => ⟨N.point b F x q,rfl⟩
  invFun := fun v => v.val.2
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨z,q⟩,h⟩
    change z = x at h
    subst z
    rfl

include N in
theorem classifying_space (H : Subgroup (FundamentalGroup X b)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (p : C(E,X)) (u : E) (hu : p u = b),
      IsCoveringMap p ∧ (FundamentalGroup.mapOfEq p hu).range = H ∧
      ∀ x : X, Nonempty ((FundamentalGroup X b ⧸ H) ≃ ↥(p ⁻¹' {x})) := by
  let F := FundamentalGroup X b ⧸ H
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  let q : F := QuotientGroup.mk (1 : FundamentalGroup X b)
  have hc : ∀ w : F, ∃ g : FundamentalGroup X b, g • q = w := by
    intro w
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
    refine ⟨g,?_⟩
    change QuotientGroup.mk (g * 1) = (QuotientGroup.mk g : F)
    rw [mul_one]
  let E := (N.core b F).TotalSpace
  let p := N.projection b F
  let u := N.point b F b q
  refine ⟨E,inferInstance,N.connected b F q hc,p,u,rfl,N.covers b F,?_,
    fun x => ⟨N.fiberEquiv b F x⟩⟩
  change (FundamentalGroup.mapOfEq p (rfl : p u = p u)).range = H
  rw [Branched.map_of_rfl]
  refine Eq.trans ?_ (MulAction.stabilizer_quotient H)
  exact Subgroup.ext (fun g => N.range_iff b F q g)

end Brunnian.Classifying
