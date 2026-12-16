module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite quotients of free groups

A finite trace of left translations on the group suffices to separate
two elements. Extend each partial generator action on that trace to a
permutation. For finite rank the set of maps to each finite target is
finite. Precomposition with a surjective endomorphism is then bijective,
so no nontrivial element can be killed.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace TranslationTrace
variable {ι : Type}

def Follows (S : Set (FreeGroup ι)) (φ : FreeGroup ι →* Equiv.Perm S) : Prop :=
  ∀ i (x : S), FreeGroup.of i * x.val ∈ S → (φ (FreeGroup.of i) x).val = FreeGroup.of i * x.val

theorem extend {S : Set (FreeGroup ι)} (hs : S.Finite) :
    ∃ φ : FreeGroup ι →* Equiv.Perm S, Follows S φ := by
  let _ := hs.to_subtype
  have h (i : ι) : ∃ σ : Equiv.Perm S, ∀ x : S, FreeGroup.of i * x.val ∈ S →
      (σ x).val = FreeGroup.of i * x.val := by
    let Y := {x : S // FreeGroup.of i * x.val ∈ S}
    let g : Y → S := fun x => ⟨_,x.property⟩
    have hg : Injective g := by
      intro x y h
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
    obtain ⟨σ,e⟩ := Equiv.Perm.exists_extending_pair (fun x : Y => x.val) g
      Subtype.val_injective hg
    exact ⟨σ,fun x hx => congrArg Subtype.val (e ⟨x,hx⟩)⟩
  choose σ e using h
  exact ⟨FreeGroup.lift σ,fun i x hx => by rw [FreeGroup.lift_apply_of];exact e i x hx⟩

/-- The trace may be enlarged, and any extension of the partial
generator actions agrees at its endpoint. -/
theorem trace (w x : FreeGroup ι) :
    ∃ T : Set (FreeGroup ι), T.Finite ∧ x ∈ T ∧ w*x ∈ T ∧
      ∀ {S : Set (FreeGroup ι)}, T ⊆ S → ∀ {φ : FreeGroup ι →* Equiv.Perm S},
        Follows S φ → ∀ y : S, y.val = x → (φ w y).val = w*x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one =>
    refine ⟨{x},finite_singleton x,rfl,by simp,?_⟩
    intro S _ φ _ y hy
    simpa using hy
  | of i =>
    refine ⟨{x,FreeGroup.of i * x},(finite_singleton _).insert _,by simp,by simp,?_⟩
    intro S hs φ hf y hy
    subst x
    exact hf i y (hs (by simp))
  | inv_of i _ =>
    refine ⟨{x,(FreeGroup.of i)⁻¹ * x},(finite_singleton _).insert _,by simp,by simp,?_⟩
    intro S hs φ hf y hy
    let z : S := ⟨(FreeGroup.of i)⁻¹ * x,hs (by simp)⟩
    have e : FreeGroup.of i * z.val = y.val := (mul_inv_cancel_left _ _).trans hy.symm
    have k : φ (FreeGroup.of i) z = y := Subtype.ext
      ((hf i z (e.symm ▸ y.property)).trans e)
    rw [map_inv,← k]
    exact congrArg Subtype.val ((φ (FreeGroup.of i)).symm_apply_apply z)
  | mul u v hu hv =>
    obtain ⟨A,ha,xa,_,ea⟩ := hv x
    obtain ⟨B,hb,_,ub,eb⟩ := hu (v*x)
    rw [mul_assoc]
    refine ⟨A ∪ B,ha.union hb,Or.inl xa,Or.inr ub,?_⟩
    intro S hs φ hf y hy
    rw [map_mul,Equiv.Perm.mul_apply]
    exact eb (subset_union_right.trans hs) hf _ (ea (subset_union_left.trans hs) hf y hy)

end TranslationTrace

variable {ι : Type}

/-- Separation by a permutation representation on a finite set. -/
theorem free_residually_finite {x y : FreeGroup ι} (h : x ≠ y) :
    ∃ (S : Set (FreeGroup ι)) (_ : S.Finite) (φ : FreeGroup ι →* Equiv.Perm S), φ x ≠ φ y := by
  obtain ⟨A,ha,a,_,ea⟩ := TranslationTrace.trace x 1
  obtain ⟨B,hb,_,_,eb⟩ := TranslationTrace.trace y 1
  obtain ⟨φ,hφ⟩ := TranslationTrace.extend (ha.union hb)
  let u : ↥(A ∪ B) := ⟨1,Or.inl a⟩
  refine ⟨_,ha.union hb,φ,fun e => h ?_⟩
  have q := ea subset_union_left hφ u rfl
  rw [e,eb subset_union_right hφ u rfl,mul_one,mul_one] at q
  exact q.symm

/-- A finite-rank free group is Hopfian. -/
theorem free_hopfian [Finite ι] (f : FreeGroup ι →* FreeGroup ι) (hf : Surjective f) :
    Injective f := by
  intro x y h
  by_contra hn
  obtain ⟨S,hs,φ,hφ⟩ := free_residually_finite hn
  classical
  let _ := hs.fintype
  let _ := Fintype.ofFinite ι
  let T := FreeGroup ι →* Equiv.Perm S
  let _ : Finite T := Finite.of_injective (fun g : T => fun i (x : S) => g (FreeGroup.of i) x)
    (fun g k e => FreeGroup.ext_hom g k (fun i => Equiv.ext (congrFun (congrFun e i))))
  let F : T → T := fun g => g.comp f
  have hi : Injective F := by
    intro g k e
    apply DFunLike.ext
    intro z
    obtain ⟨a,rfl⟩ := hf z
    exact DFunLike.congr_fun e a
  obtain ⟨g,hg⟩ := Finite.surjective_of_injective hi φ
  exact hφ (by rw [← hg];exact congrArg g h)

end Brunnian
