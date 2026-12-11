import SurfaceConcordance.Labels
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The quotient of the integral free abelian group in Definition 3.1.
Its relations kill the identity and identify the reversed generator with
the negative of the original generator. -/

noncomputable section
namespace SurfaceConcordance
namespace SignedTarget
variable {G : Type*} [Group G] (H : Subgroup G)
abbrev Index := Label H × ℤ
abbrev Chains := Index H →₀ ℤ

def reverse (i : Index H) : Index H := (reverseLabel H i.1, -i.2)

@[simp] theorem reverse_reverse (i : Index H) : reverse H (reverse H i) = i := by
  simp [reverse]

def unitIndex : Index H := (label H 1, 0)
def generator (i : Index H) : Chains H := Finsupp.single i 1

def relations : AddSubgroup (Chains H) := AddSubgroup.closure
  ({generator H (unitIndex H)} ∪ Set.range fun i => generator H i + generator H (reverse H i))

abbrev Target := Chains H ⧸ relations H

def basisClass (i : Index H) : Target H :=
  QuotientAddGroup.mk' (relations H) (generator H i)

@[simp] theorem basisClass_unit : basisClass H (unitIndex H) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).2
  exact AddSubgroup.subset_closure (Set.mem_union_left _ (Set.mem_singleton _))

theorem basisClass_reverse (i : Index H) : basisClass H (reverse H i) = -basisClass H i := by
  apply eq_neg_of_add_eq_zero_left
  change QuotientAddGroup.mk' _ _ + QuotientAddGroup.mk' _ _ = _
  rw [← map_add, add_comm]
  apply (QuotientAddGroup.eq_zero_iff _).2
  exact AddSubgroup.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))

/-- The signed contribution of one double point is independent of which
preimage is called first, given that reversal negates the integer sign. -/
theorem signed_reverse (sgn : ℤ) (i : Index H) :
    (-sgn) • basisClass H (reverse H i) = sgn • basisClass H i := by
  simp [basisClass_reverse]

def coordinateIndex (c : Coordinate H) : Index H := (c.1, 0)

@[simp] theorem reverse_coordinateIndex (c : Coordinate H) :
    reverse H (coordinateIndex H c) = coordinateIndex H c := by simp [reverse, coordinateIndex, c.2.1]

def coordinateHomInt (c : Coordinate H) : ℤ →+ Target H :=
  (QuotientAddGroup.mk' (relations H)).comp (Finsupp.singleAddHom (coordinateIndex H c))

theorem coordinateHomInt_two (c : Coordinate H) : coordinateHomInt H c 2 = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).2
  let a := coordinateIndex H c
  have h : generator H a + generator H (reverse H a) ∈ relations H :=
    AddSubgroup.subset_closure (Set.mem_union_right _ (Set.mem_range_self a))
  have ha : reverse H a = a := reverse_coordinateIndex H c
  rw [ha] at h
  change Finsupp.single a 1 + Finsupp.single a 1 ∈ relations H at h
  rw [← Finsupp.single_add] at h
  exact h

def coordinateHom (c : Coordinate H) : ZMod 2 →+ Target H :=
  ZMod.lift 2 ⟨coordinateHomInt H c, coordinateHomInt_two H c⟩

/-- The manuscript's map on the direct sum. -/
def iota : ObstructionVector H →+ Target H := Finsupp.liftAddHom (coordinateHom H)

theorem iota_single_int (c : Coordinate H) (n : ℤ) :
    iota H (Finsupp.single c (n : ZMod 2)) =
      QuotientAddGroup.mk' (relations H) (Finsupp.single (coordinateIndex H c) n) := by
  rw [iota, Finsupp.liftAddHom_apply_single, coordinateHom, ZMod.lift_coe]
  rfl

def parity (c : Coordinate H) : Chains H →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (Finsupp.applyAddHom (coordinateIndex H c))

theorem parity_kills (c : Coordinate H) : relations H ≤ (parity H c).ker := by
  classical
  apply (AddSubgroup.closure_le _).mpr
  intro v hv
  change parity H c v = 0
  rcases hv with h | ⟨i, rfl⟩
  · have hu : unitIndex H ≠ coordinateIndex H c := fun e => c.2.2 (congrArg Prod.fst e).symm
    rcases Set.mem_singleton_iff.mp h with rfl
    simp [parity, generator, hu, Finsupp.applyAddHom]
  · have he : reverse H i = coordinateIndex H c ↔ i = coordinateIndex H c := by
      constructor
      · intro h
        simpa only [reverse_reverse, reverse_coordinateIndex] using congrArg (reverse H) h
      · rintro rfl
        exact reverse_coordinateIndex H c
    by_cases hi : i = coordinateIndex H c
    · subst i
      simp [parity, generator, Finsupp.applyAddHom]
      decide
    · simp [parity, generator, hi, he, Finsupp.applyAddHom]

def readCoordinate (c : Coordinate H) : Target H →+ ZMod 2 :=
  QuotientAddGroup.lift (relations H) (parity H c) (parity_kills H c)

theorem read_iota (c : Coordinate H) (v : ObstructionVector H) :
    readCoordinate H c (iota H v) = v c := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single d x =>
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [iota_single_int]
    change ((Finsupp.single (coordinateIndex H d) n (coordinateIndex H c) : ℤ) : ZMod 2) = _
    by_cases hd : d = c
    · subst d
      simp
    · have hi : coordinateIndex H d ≠ coordinateIndex H c := fun e => hd (Subtype.ext (congrArg Prod.fst e))
      simp [hi, hd]

theorem iota_injective : Function.Injective (iota H) := by
  intro v w e
  ext c
  simpa only [read_iota] using congrArg (readCoordinate H c) e

end SignedTarget
end SurfaceConcordance
