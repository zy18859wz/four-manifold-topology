module

public import Brunnian.Algebra.Axis
public import Brunnian.CoverGroups.QuotientBasis
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Deletion of components in free meridian coordinates

The target of deletion has exactly the surviving letters. A quotient
calculation proves the formula on every word, retaining the original
choices of paths to all the meridians.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Subgroup CoverGroups

variable {ι : Type} {w : FreeGroup ι} {A : Set ι}

open Classical in
def retain (A : Set ι) : FreeGroup ι →* FreeGroup A :=
  FreeGroup.lift (fun i => if h : i ∈ A then FreeGroup.of ⟨i,h⟩ else 1)

@[simp] theorem retain_mem {i : ι} (h : i ∈ A) :
    retain A (FreeGroup.of i) = FreeGroup.of ⟨i,h⟩ := by simp [retain,h]

@[simp] theorem retain_notMem {i : ι} (h : i ∉ A) :
    retain A (FreeGroup.of i) = 1 := by simp [retain,h]

/-- Nontrivial before deletion, trivial after deleting each one letter. -/
def BrunnianWord (w : FreeGroup ι) : Prop :=
  w ≠ 1 ∧ ∀ i, retain {j | j ≠ i} w = 1

theorem BrunnianWord.vanish {G : Type} [Group G] (h : BrunnianWord w)
    (φ : FreeGroup ι →* G) {i : ι} (hi : φ (FreeGroup.of i) = 1) : φ w = 1 := by
  let f : FreeGroup {j // j ≠ i} →* G := FreeGroup.lift fun j => φ (FreeGroup.of j.val)
  have eq : f.comp (retain {j | j ≠ i}) = φ := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply]
    by_cases he : j = i
    · subst j
      rw [retain_notMem (by simp),map_one,hi]
    · rw [retain_mem (show j ∈ {k | k ≠ i} from he)]
      exact FreeGroup.lift_apply_of
  rw [← eq,MonoidHom.comp_apply,h.2,map_one]

theorem BrunnianWord.deleted (h : BrunnianWord w) (ha : A ≠ univ) : retain A w = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ A := by
    by_contra! hn
    exact ha (eq_univ_of_forall hn)
  exact h.vanish (retain A) (retain_notMem hi)

theorem BrunnianWord.axis {m : ℕ} {p : Fin m → ℕ} (hm : 2 ≤ m)
    (hp : ∀ i, 0 < p i) : BrunnianWord (axisWord p) :=
  ⟨axisWord_ne_one hm hp,fun i =>
    axisWord_map_eq_one (retain {j | j ≠ i}) i (retain_notMem (by simp))⟩

theorem kept_basis {G K : Type} [Group G] [Group K]
    (A : Set ι) (b : FreeGroup ι ≃* G) (q : G →* K) (hs : Surjective q)
    (hk : q.ker = normalClosure (range fun i : {i // i ∉ A} => b (FreeGroup.of i.val))) :
    ∃ c : FreeGroup A ≃* K, ∀ x, q (b x) = c (retain A x) := by
  classical
  have hk' : q.ker = killedBasis b Aᶜ := by
    rw [hk,killedBasis]
    apply congrArg normalClosure
    ext z
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  let e : A ≃ {i // i ∉ Aᶜ} :=
    ⟨fun i => ⟨i.val,fun h => h i.property⟩,fun i => ⟨i.val,not_not.mp i.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let r := survivingBasis b Aᶜ q.ker hk'
  let s := QuotientGroup.quotientKerEquivOfSurjective q hs
  let c := (FreeGroup.freeGroupCongr e).trans (r.trans s)
  have he : q.comp b.toMonoidHom = c.toMonoidHom.comp (retain A) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
    by_cases hi : i ∈ A
    · rw [retain_mem hi]
      change _ = s (r (FreeGroup.freeGroupCongr e (FreeGroup.of _)))
      rw [FreeGroup.freeGroupCongr_apply,FreeGroup.map.of]
      unfold r
      rw [survivingBasis_of]
      rfl
    · rw [retain_notMem hi,map_one]
      apply MonoidHom.mem_ker.mp
      rw [hk']
      exact subset_normalClosure ⟨i,hi,rfl⟩
  exact ⟨c,fun x => DFunLike.congr_fun he x⟩

end Brunnian
