module

public import Formal.LocalInputs
public import Formal.SmoothCompression

@[expose] public section
noncomputable section

namespace Niu

theorem word_mem (K : Subgroup RS) {δ : ℕ → RS} (h : ∀ n, δ n ∈ K) (a : A) :
    word δ a ∈ K := by
  apply K.list_prod_mem
  intro f hf
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf
  exact K.zpow_mem (h n) _

/-- Group multiplication is used in the quotient. No commutativity of the
chosen representatives is implicit in this definition. -/
def smoothLocal (δ : ℕ → RS) : A →* DSS where
  toFun a := a.toAdd.prod (fun n z => (qD (δ n)) ^ z)
  map_one' := by
    change (0 : Coeff).prod _ = 1
    simp
  map_mul' a b := by
    change (a.toAdd+b.toAdd).prod _ = _
    exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem smoothLocal_apply (δ : ℕ → RS) (a : A) :
    smoothLocal δ a = qD (word δ a) := by
  have he := List.prod_toFinset (fun n => qD (δ n) ^ (a.toAdd n))
    (Finset.sort_nodup a.toAdd.support (· ≤ ·))
  rw [Finset.sort_toFinset] at he
  rw [word,map_list_prod,List.map_map]
  change (∏ n ∈ a.toAdd.support, qD (δ n) ^ (a.toAdd n)) = _
  simpa only [Function.comp_def,map_zpow] using he

def j (δ : ℕ → RS) : A →* B := forgetD.comp (smoothLocal δ)

theorem j_apply (δ : ℕ → RS) (a : A) : j δ a = qB (word δ a).val := by
  rw [j,MonoidHom.comp_apply,smoothLocal_apply,forgetD_qD]

theorem E5_iff (δ : ℕ → RS) : E5 δ ↔ Function.Injective (j δ) := by
  rw [injective_iff_map_eq_one]
  constructor
  · intro h a ha
    apply Multiplicative.toAdd.injective
    apply h
    apply qB_eq_iff.mp
    rw [← j_apply,ha,map_one]
  · intro h a hp
    have ha : j δ a = 1 := by
      rw [j_apply,qB_eq_iff.mpr hp,map_one]
    rw [h a ha]
    rfl

theorem j_injective {δ : ℕ → RS} (h : E5 δ) : Function.Injective (j δ) :=
  (E5_iff δ).mp h

end Niu
