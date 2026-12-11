import SurfaceConcordance.RaisedPreferred

/-! The full signed group of Qiao, Definition 2.5. The index set is the
double-coset space in the actual ambient fundamental group, with no
choice of splitting of that group. Only the zero-winding part of the
manuscript's split target is needed to transport the raised sum. -/
noncomputable section
namespace SurfaceConcordance.Qiao
variable {G K : Type*} [Group G] [Group K] (H : Subgroup G) (J : Subgroup K)
abbrev Chains := Label J →₀ ℤ
def gen (d : Label J) : Chains J := Finsupp.single d 1
def relations : AddSubgroup (Chains J) := AddSubgroup.closure
  ({gen J (label J 1)} ∪ Set.range fun d => gen J d + gen J (reverseLabel J d))
abbrev Target := Chains J ⧸ relations J
def basis (d : Label J) : Target J := QuotientAddGroup.mk' (relations J) (gen J d)

@[simp] theorem basis_unit : basis J (label J 1) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))

theorem basis_reverse (d : Label J) : basis J (reverseLabel J d) = -basis J d := by
  apply eq_neg_of_add_eq_zero_left
  unfold basis
  rw [← map_add,add_comm]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure (Set.mem_union_right _ (Set.mem_range_self d))

variable (φ : G →* K) (le : ∀ a ∈ H, φ a ∈ J)
def onLabel : Label H → Label J := Quotient.map' φ (by
  intro a b h
  obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.rel_iff.mp h
  exact DoubleCoset.rel_iff.mpr ⟨φ u,le u hu,φ v,le v hv,by simp⟩)

theorem onLabel_reverse (d : Label H) :
    onLabel H J φ le (reverseLabel H d) = reverseLabel J (onLabel H J φ le d) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep d
  change label J (φ a⁻¹) = label J (φ a)⁻¹
  rw [map_inv]

def transferTerm (i : SignedTarget.Index H) : Target J :=
  if i.2 = 0 then basis J (onLabel H J φ le i.1) else 0

def onChains : SignedTarget.Chains H →+ Target J :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ (transferTerm H J φ le i)

theorem on_generator (i : SignedTarget.Index H) :
    onChains H J φ le (SignedTarget.generator H i) = transferTerm H J φ le i := by
  simp [onChains,SignedTarget.generator,Finsupp.liftAddHom_apply_single]

theorem kills_relations : SignedTarget.relations H ≤ (onChains H J φ le).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro a ha
  change onChains H J φ le a = 0
  rcases ha with h | ⟨i,rfl⟩
  · rcases Set.mem_singleton_iff.mp h with rfl
    rw [on_generator]
    change (if (0:ℤ) = 0 then basis J (label J (φ 1)) else 0) = 0
    simp
  · rw [map_add,on_generator,on_generator]
    by_cases hi : i.2 = 0 <;>
      simp [transferTerm,SignedTarget.reverse,hi,onLabel_reverse,basis_reverse]

/-- A homomorphism defined on the entire quotient, killing nonzero winding.
It is only used on sums supported at winding zero. -/
def transfer : SignedTarget.Target H →+ Target J :=
  QuotientAddGroup.lift _ _ (kills_relations H J φ le)

theorem transfer_zero_winding (d : Label H) :
    transfer H J φ le (SignedTarget.basisClass H (d,0)) = basis J (onLabel H J φ le d) := by
  change onChains H J φ le (SignedTarget.generator H (d,0)) = _
  rw [on_generator]
  simp [transferTerm]
end SurfaceConcordance.Qiao
