import EmbeddedSurfaces.Algebra.FreeBoundary
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.List.OfFn

/-! # The two boundary words of a twice-punctured surface

In the conventional free presentation of the fundamental group of a compact
oriented surface of genus r with two boundary components, the oriented
boundary words are c and (∏[aᵢ,bᵢ] c)⁻¹. We distinguish all nonzero powers
by mapping every handle onto the same free pair and killing c. This is an
algebraic computation in the free presentation.
-/

namespace EmbeddedSurfaces.FreeBoundary
open Subgroup FreeGroup
open scoped commutatorElement

inductive Letter (r : ℕ)
  | a : Fin r → Letter r
  | b : Fin r → Letter r
  | c : Letter r
deriving DecidableEq

abbrev SurfaceFree (r : ℕ) := FreeGroup (Letter r)

/-- First boundary in the standard basis. -/
def firstBoundary (r : ℕ) : SurfaceFree r := FreeGroup.of .c

/-- Second boundary, with the inverse required by the oriented surface relation. -/
def secondBoundary (r : ℕ) : SurfaceFree r :=
  ((List.ofFn fun i : Fin r =>
     ⁅FreeGroup.of (Letter.a i), FreeGroup.of (Letter.b i)⁆).prod * firstBoundary r)⁻¹

private def boundaryHom (r : ℕ) : SurfaceFree r →* FreeGroup Unit :=
  FreeGroup.lift fun s => match s with
    | .a _ | .b _ => 1
    | .c => FreeGroup.of ()

private def handleHom (r : ℕ) : SurfaceFree r →* FreeGroup Bool :=
  FreeGroup.lift fun s => match s with
    | .a _ => FreeGroup.of true
    | .b _ => FreeGroup.of false
    | .c => 1

private theorem boundaryHom_second (r : ℕ) :
    boundaryHom r (secondBoundary r) = (FreeGroup.of ())⁻¹ := by
  simp [firstBoundary, secondBoundary, boundaryHom, map_list_prod, List.map_ofFn,
    Function.comp_def, List.ofFn_const, commutatorElement_def]

private theorem handleHom_second (r : ℕ) :
    handleHom r (secondBoundary r) =
      (⁅FreeGroup.of true, FreeGroup.of false⁆ ^ r)⁻¹ := by
  simp [firstBoundary, secondBoundary, handleHom, map_list_prod, List.map_ofFn,
    Function.comp_def, List.ofFn_const, map_commutatorElement]

private theorem generator_rootFree {α : Type*} (a : α) : RootFree (FreeGroup.of a) := by
  classical
  apply rootFree_of_count_one (letter := (a,true)) <;> simp

private theorem rootFree_of_hom {P Q : Type*} [Group P] [Group Q] (f : P →* Q) {w : P}
    (h : RootFree (f w)) : RootFree w := fun u n hn => h (f u) n (by rw [← map_zpow, hn])

private theorem RootFree.inv {P : Type*} [Group P] {w : P} (h : RootFree w) :
    RootFree w⁻¹ := fun u n hn => h u⁻¹ n (by simp [hn])

theorem boundary_roots (r : ℕ) : RootFree (firstBoundary r) ∧ RootFree (secondBoundary r) := by
  refine ⟨generator_rootFree _, rootFree_of_hom (boundaryHom r) ?_⟩
  rw [boundaryHom_second]
  exact (generator_rootFree ()).inv

theorem boundary_nontrivial (r : ℕ) : firstBoundary r ≠ 1 ∧ secondBoundary r ≠ 1 := by
  have h {w : SurfaceFree r} (hr : RootFree w) : w ≠ 1 := by
    rintro rfl
    have := hr 1 0 (zpow_zero _)
    omega
  exact ⟨h (boundary_roots r).1, h (boundary_roots r).2⟩

private theorem handle_commutator_ne : ⁅FreeGroup.of true, FreeGroup.of false⁆ ≠ 1 := by
  intro h
  have h' := commutatorElement_eq_one_iff_commute.mp h
  have hm := FreeGroup.commute_of_iff.mp h'.symm
  simpa using (FreeGroup.mem_zpowers_of_iff.mp hm) (true,true) (by simp)

/-- For positive genus no conjugate of a nonzero power of the second boundary
is a power (even the zeroth power) of the first boundary. -/
theorem boundary_powers_nonconjugate {r : ℕ} (hr : r ≠ 0) (x : SurfaceFree r)
    (m n : ℤ) (hn : n ≠ 0) :
    MulAut.conj x (secondBoundary r ^ n) ≠ firstBoundary r ^ m := by
  intro h
  have hf : handleHom r (firstBoundary r) = 1 := by simp [firstBoundary, handleHom]
  have h' : handleHom r x * ((handleHom r (secondBoundary r)) ^ n) * (handleHom r x)⁻¹ = 1 := calc
    _ = handleHom r (MulAut.conj x (secondBoundary r ^ n)) := by simp [MulAut.conj_apply]
    _ = _ := by rw [h, map_zpow, hf, one_zpow]
  rw [handleHom_second] at h'
  have hz : ((⁅FreeGroup.of true, FreeGroup.of false⁆ ^ r)⁻¹) ^ n = 1 := by
    simpa [mul_assoc] using congrArg (fun y => (handleHom r x)⁻¹ * y * handleHom r x) h'
  simp [hn, hr, handle_commutator_ne] at hz

/-- Every conjugate of the second boundary cyclic subgroup intersects the
first trivially. The quantifier over conjugators also covers rebasing. -/
theorem boundary_cyclic_disjoint {r : ℕ} (hr : r ≠ 0) (x : SurfaceFree r) :
    (zpowers (secondBoundary r)).map (MulAut.conj x).toMonoidHom ⊓
      zpowers (firstBoundary r) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro y ⟨⟨_, ⟨n, rfl⟩, hy⟩, ⟨m, hm⟩⟩
  by_cases hn : n = 0
  · simpa [hn] using hy.symm
  · exact (boundary_powers_nonconjugate hr x m n hn (hy.trans hm.symm)).elim

end EmbeddedSurfaces.FreeBoundary
