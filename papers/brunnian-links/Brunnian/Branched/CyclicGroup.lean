module

public import Brunnian.Branched.Construction

/-!
# The unique cyclic subgroup of a specified finite index

The group here is abstractly infinite cyclic. Its concrete identification
with the integers may be reversed. These lemmas keep the orientation
chosen downstairs and select the corresponding generator upstairs.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Subgroup Multiplicative

variable {G A : Type} [Group G] [Group A] {d : ℕ}

theorem cyclic_comm (e : Zed ≃* G) (x y : G) : x * y = y * x := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [← map_mul,← map_mul,mul_comm]

theorem cyclic_normal (e : Zed ≃* G) (N : Subgroup G) : N.Normal where
  conj_mem x hx g := by rw [cyclic_comm e g x,mul_inv_cancel_right]; exact hx

def reduction (e : Zed ≃* G) (d : ℕ) : G →* CyclicGroup d where
  toFun x := ofAdd ((e.symm x).toAdd : ZMod d)
  map_one' := by simp
  map_mul' x y := by simp

@[simp] theorem reduction_gen (e : Zed ≃* G) (d : ℕ) :
    reduction e d (e zGen) = ofAdd 1 := by simp [reduction,zGen]

theorem reduction_iff (e : Zed ≃* G) (x : G) :
    reduction e d x = 1 ↔ ∃ z : Zed, e z ^ d = x := by
  constructor
  · intro h
    have hz : ((e.symm x).toAdd : ZMod d) = 0 := congrArg toAdd h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨ofAdd k,?_⟩
    apply e.symm.injective
    apply toAdd.injective
    rw [map_pow,MulEquiv.symm_apply_apply,hk,toAdd_pow,toAdd_ofAdd,nsmul_eq_mul]
  · rintro ⟨z,rfl⟩
    rw [map_pow]
    apply toAdd.injective
    simp [nsmul_eq_mul]

theorem character_index [NeZero d] {χ : G →* CyclicGroup d} {x : G}
    (h : χ x = ofAdd 1) : χ.ker.index = d := by
  rw [index_ker,χ.range_eq_top_of_surjective (CoverGroups.surjective_of_generator h),
    Nat.card_congr (Subgroup.topEquiv (G := CyclicGroup d)).toEquiv,
    Nat.card_congr (toAdd : CyclicGroup d ≃ ZMod d),Nat.card_eq_fintype_card,ZMod.card]

theorem same_index [NeZero d] {L R : Subgroup G} (h : L ≤ R)
    (hl : L.index = d) (hr : R.index = d) : L = R := by
  let : R.FiniteIndex := ⟨by rw [hr]; exact NeZero.ne _⟩
  exact eq_of_index_dvd_index h (by rw [hl,hr])

theorem index_subgroup [NeZero d] (e : Zed ≃* G) {L : Subgroup G}
    (h : L.index = d) : L = (reduction e d).ker := by
  let := cyclic_normal e L
  symm
  refine same_index ?_ (character_index (reduction_gen e d)) h
  intro x hx
  obtain ⟨z,rfl⟩ := (reduction_iff e x).mp (MonoidHom.mem_ker.mp hx)
  rw [← h]
  exact L.pow_index_mem _

theorem index_power [NeZero d] (e : Zed ≃* G) {L : Subgroup G}
    (h : L.index = d) {x : G} : x ∈ L ↔ ∃ z : G, z ^ d = x := by
  rw [index_subgroup e h,MonoidHom.mem_ker,reduction_iff e]
  exact ⟨fun ⟨z,hz⟩ => ⟨e z,hz⟩,fun ⟨z,hz⟩ =>
    ⟨e.symm z,by rw [e.apply_symm_apply,hz]⟩⟩

/-- Select a generator of the covering circle so that the indicated
orientation downstairs is respected. -/
theorem covering_generator [NeZero d] (e : Zed ≃* G) {p : A →* G} (hi : Injective p)
    (hr : p.range.index = d) :
    ∃ c : Zed ≃* A, p (c zGen) = e zGen ^ d := by
  have hp : e zGen ^ d ∈ p.range := (index_power e hr).mpr ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := hp
  let t : Zed →* A := {
    toFun z := x ^ z.toAdd
    map_one' := zpow_zero _
    map_mul' y z := zpow_add _ y.toAdd z.toAdd }
  have ht (z : Zed) : p (t z) = e (z ^ d) := by
    change p (x ^ z.toAdd) = _
    rw [map_zpow,hx,← map_pow,← map_zpow]
    congr 1
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zGen_pow,zpow_natCast]
  have ht' : Bijective t := by
    constructor
    · intro z w h
      have h' := congrArg p h
      rw [ht,ht,e.injective.eq_iff] at h'
      apply toAdd.injective
      have he := congrArg toAdd h'
      rw [toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul] at he
      exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne d)) he
    · intro y
      obtain ⟨z,hz⟩ := (index_power e hr).mp (show p y ∈ p.range from ⟨y,rfl⟩)
      exact ⟨e.symm z,hi (by rw [ht,map_pow,e.apply_symm_apply,hz])⟩
  exact ⟨MulEquiv.ofBijective t ht',by change p (t zGen) = _; rw [ht,map_pow]⟩

end Brunnian.Branched
