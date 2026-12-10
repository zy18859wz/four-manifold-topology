import VerticalSeed
import EmbeddedSurfaces.Algebra.SeedIntersections

/-! The oriented boundary of the one-punctured genus-r handle surface, with
a distinguished pair of handle generators. -/
namespace EmbeddedSurfaces.EvenSeam
open FreeGroup FreeBoundary
open scoped commutatorElement
abbrev F (r : ℕ) := FreeGroup (Fin r × Bool)
def a {r : ℕ} (i : Fin r) : F r := FreeGroup.of (i,true)
def b {r : ℕ} (i : Fin r) : F r := FreeGroup.of (i,false)
def seam (r : ℕ) : F r := (List.ofFn fun i : Fin r => ⁅a i,b i⁆).prod

private def handle (r : ℕ) : F (r+1) →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i.1 = 0 then FreeGroup.of i.2 else 1

theorem seam_projects (r : ℕ) : handle r (seam (r+1)) = ⁅FreeGroup.of true,FreeGroup.of false⁆ := by
  simp only [seam,map_list_prod,List.map_ofFn,Function.comp_def,map_commutatorElement,a,b,handle,FreeGroup.lift_apply_of]
  rw [List.ofFn_succ]
  simp [commutatorElement_def]

theorem seam_root (r : ℕ) : RootFree (seam (r+1)) := by
  have hr : RootFree ⁅FreeGroup.of true,FreeGroup.of false⁆ := by
    apply rootFree_of_count_one (letter := (true,true))
    · refine ⟨FreeGroup.isReduced_toWord,?_⟩
      intro a ha b hb
      change a ∈ some (false,false) at ha
      change b ∈ some (true,true) at hb
      rw [Option.mem_some_iff] at ha hb
      subst a; subst b; decide
    · decide
  intro x n h
  apply hr (handle r x) n
  rw [← map_zpow,h,seam_projects]

theorem seam_ne (r : ℕ) : seam (r+1) ≠ 1 := by
  intro h
  have := seam_root r 1 0 ((zpow_zero _).trans h.symm)
  omega

def count {r : ℕ} (i : Fin r × Bool) : F r →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = i then Multiplicative.ofAdd 1 else 1

theorem seam_count {r : ℕ} (i : Fin r × Bool) : count i (seam r) = 1 := by
  have h (a b : Multiplicative ℤ) : ⁅a,b⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr (Commute.all a b)
  simp [seam,map_list_prod,List.map_ofFn,Function.comp_def,map_commutatorElement,h]

theorem letter_out {r : ℕ} (i : Fin r × Bool) : FreeGroup.of i ∉ Subgroup.zpowers (seam r) := by
  rintro ⟨n,h⟩
  have he := congrArg (count i) h
  change count i (seam r ^ n) = count i (FreeGroup.of i) at he
  rw [map_zpow,seam_count,one_zpow] at he
  simp only [count,FreeGroup.lift_apply_of,ite_true] at he
  exact (by decide : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1) he

theorem separated (r : ℕ) (x : F (r+1)) (hx : x ∉ Subgroup.zpowers (seam (r+1))) :
    Subgroup.zpowers (seam (r+1)) ⊓ (Subgroup.zpowers (seam (r+1))).map (MulAut.conj x).toMonoidHom = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  change y = 1
  by_contra h
  exact hx (FreeBoundary.malnormal_zpowers (seam_root r) x y hy.1 h hy.2)

theorem first_count {r : ℕ} (i : Fin r) : count (i,true) (a i * b i) = Multiplicative.ofAdd 1 := by
  simp [a,b,count]

/-- The integral coordinate sends one to the chosen (positively oriented)
boundary word, including the actual chosen generator. -/
noncomputable def coordinate {F : Type*} [Group F] [IsMulTorsionFree F] (w : F) (hne : w ≠ 1) :
    Multiplicative ℤ ≃* Subgroup.zpowers w :=
  (MonoidHom.ofInjective (f := zpowersHom F w)
    (fun _ _ h => IsMulTorsionFree.zpow_right_injective hne h)).trans
    (MulEquiv.subgroupCongr (by ext g; rfl))

@[simp] theorem coordinate_one {F : Type*} [Group F] [IsMulTorsionFree F] (w : F) (hne : w ≠ 1) :
    ((coordinate w hne (Multiplicative.ofAdd 1) : Subgroup.zpowers w) : F) = w := zpow_one _

end EmbeddedSurfaces.EvenSeam
