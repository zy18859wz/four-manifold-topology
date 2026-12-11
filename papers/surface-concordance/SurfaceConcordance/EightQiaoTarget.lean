import SurfaceConcordance.EightQiaoLabels

/-! Total signed-group comparison, including every nonzero winding summand. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {G K : Type*} [Group G] [Group K] (H : Subgroup G) (J : Subgroup K)
    (σ : K ≃* G × Multiplicative ℤ)
    (image : ∀ a, a ∈ J ↔ (σ a).1 ∈ H ∧ (σ a).2 = 1)

def toSplitChains : Chains J →+ SignedTarget.Target H :=
  Finsupp.liftAddHom fun d => zmultiplesHom _
    (SignedTarget.basisClass H (split H J σ image d))

def fromSplitChains : SignedTarget.Chains H →+ Target J :=
  Finsupp.liftAddHom fun d => zmultiplesHom _ (basis J ((indices H J σ image).symm d))

theorem toSplit_gen (d : Label J) :
    toSplitChains H J σ image (gen J d) = SignedTarget.basisClass H (split H J σ image d) := by
  simp [toSplitChains, gen]

theorem fromSplit_gen (i : SignedTarget.Index H) :
    fromSplitChains H J σ image (SignedTarget.generator H i) =
      basis J ((indices H J σ image).symm i) := by
  simp [fromSplitChains, SignedTarget.generator]

def toSplit : Target J →+ SignedTarget.Target H :=
  QuotientAddGroup.lift _ (toSplitChains H J σ image) (by
    apply (AddSubgroup.closure_le _).mpr
    intro a ha
    change toSplitChains H J σ image a = 0
    rcases ha with h | ⟨d,rfl⟩
    · rcases Set.mem_singleton_iff.mp h with rfl
      rw [toSplit_gen,split_unit,SignedTarget.basisClass_unit]
    · rw [map_add,toSplit_gen,toSplit_gen,split_reverse,SignedTarget.basisClass_reverse,add_neg_cancel])

def fromSplit : SignedTarget.Target H →+ Target J :=
  QuotientAddGroup.lift _ (fromSplitChains H J σ image) (by
    apply (AddSubgroup.closure_le _).mpr
    intro a ha
    change fromSplitChains H J σ image a = 0
    rcases ha with h | ⟨d,rfl⟩
    · rcases Set.mem_singleton_iff.mp h with rfl
      rw [fromSplit_gen,indices_unit,basis_unit]
    · rw [map_add,fromSplit_gen,fromSplit_gen,indices_reverse,basis_reverse,add_neg_cancel])

theorem toSplit_basis (d : Label J) :
    toSplit H J σ image (basis J d) = SignedTarget.basisClass H (split H J σ image d) :=
  toSplit_gen _ _ _ _ _

theorem fromSplit_basis (i : SignedTarget.Index H) :
    fromSplit H J σ image (SignedTarget.basisClass H i) =
      basis J ((indices H J σ image).symm i) := fromSplit_gen _ _ _ _ _

def comparison : Target J ≃+ SignedTarget.Target H :=
  { toFun := toSplit H J σ image
    invFun := fromSplit H J σ image
    map_add' := map_add _
    right_inv := by
      intro x
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (SignedTarget.relations H) x
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add,ha,hb]
      | single d n =>
        have e : Finsupp.single d n = n • SignedTarget.generator H d := by simp [SignedTarget.generator]
        rw [e,map_zsmul,map_zsmul,map_zsmul]
        exact congrArg (n • ·) (show toSplit H J σ image
          (fromSplit H J σ image (SignedTarget.basisClass H d)) = SignedTarget.basisClass H d by
            rw [fromSplit_basis,toSplit_basis]
            exact congrArg _ ((indices H J σ image).apply_symm_apply d))
    left_inv := by
      intro x
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (relations J) x
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add,ha,hb]
      | single d n =>
        have e : Finsupp.single d n = n • gen J d := by simp [gen]
        rw [e,map_zsmul,map_zsmul,map_zsmul]
        exact congrArg (n • ·) (show fromSplit H J σ image
          (toSplit H J σ image (basis J d)) = basis J d by
            rw [toSplit_basis,fromSplit_basis]
            exact congrArg _ ((indices H J σ image).symm_apply_apply d)) }

theorem comparison_basis (d : Label J) :
    comparison H J σ image (basis J d) = SignedTarget.basisClass H (split H J σ image d) :=
  toSplit_basis _ _ _ _ _

end SurfaceConcordance.Qiao.Full
