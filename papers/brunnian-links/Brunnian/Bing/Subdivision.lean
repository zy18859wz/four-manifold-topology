module

public import Brunnian.Bing.CutCover
public import Brunnian.Algebra.Residual
public import Mathlib.Topology.Subpath
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Subdivision, generation and the dual basis

Restrict a path to finitely many closed subintervals, each mapped to
one open set. Multiplication in the fundamental group shows that the
labels of these sets generate its class. In a free group of the same
finite rank, generation already implies that the labels give a basis.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open CategoryTheory Set Function

variable {X : Four} {ι : Type} {x y : X.pts}

theorem basedPath_refl (δ : Basings X) (x : X.pts) :
    basedPath δ (Path.refl x) = 1 := by
  apply End.ext
  change (δ x).inv ≫ 𝟙 (FundamentalGroupoid.mk x) ≫ (δ x).hom = 𝟙 _
  simp

theorem path_subgroup (δ : Basings X) (H : Subgroup X.π) (A : ι → Set X.pts)
    (openA : ∀ i, IsOpen (A i))
    (localA : ∀ i {x y : X.pts} (p : Path x y), range p ⊆ A i → basedPath δ p ∈ H)
    (p : Path x y) (cover : ∀ z ∈ range p, ∃ i, z ∈ A i) : basedPath δ p ∈ H := by
  have hc : univ ⊆ ⋃ i, p ⁻¹' A i :=
    fun t _ => mem_iUnion.mpr (cover (p t) ⟨t,rfl⟩)
  obtain ⟨t,t₀,tm,⟨n,tn⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (openA i).preimage p.continuous) hc
  have step (k : ℕ) : basedPath δ (p.subpath (t 0) (t k)) ∈ H := by
    induction k with
    | zero => rw [Path.subpath_self,basedPath_refl]; exact H.one_mem
    | succ k ih =>
      obtain ⟨i,hi⟩ := sub k
      have h : range (p.subpath (t k) (t (k+1))) ⊆ A i := by
        rw [Path.range_subpath_of_le _ _ _ (tm (Nat.le_succ k))]
        exact image_subset_iff.mpr hi
      rw [← basedPath_homotopic δ ⟨Path.Homotopy.subpathTransSubpath p (t 0) (t k) (t (k+1))⟩,
        basedPath_mul]
      exact H.mul_mem (localA i _ h) ih
  have he := step n
  rw [t₀,tn n le_rfl] at he
  have eq : basedPath δ (p.subpath 0 1) = basedPath δ p := by
    apply basedPath_eq
    intro t
    rw [Path.subpath_zero_one]
    rfl
  exact eq ▸ he

namespace CutCover
variable {C : CutCover X ι} {δ : Basings X} {g : ι → X.π}

theorem Reads.generated (h : C.Reads δ g) (H : Subgroup X.π) (J : Set ι)
    (hg : ∀ i ∈ J, g i ∈ H) (p : Path x y)
    (hc : ∀ z ∈ range p, z ∈ C.U ∨ ∃ i ∈ J, z ∈ C.N i) : basedPath δ p ∈ H := by
  let A : Option J → Set X.pts
    | none => C.U
    | some i => C.N i
  have ho : ∀ i, IsOpen (A i)
    | none => C.openU
    | some i => C.openN i
  apply path_subgroup δ H A ho _ p
  · intro z hz
    rcases hc z hz with h|⟨i,hi,hz⟩
    · exact ⟨none,h⟩
    · exact ⟨some ⟨i,hi⟩,hz⟩
  · intro j b c q hq
    cases j with
    | none => rw [h.base q hq];exact H.one_mem
    | some i =>
      have e (z : X.pts) : C.tag g i z ∈ H := by
        unfold tag
        split
        · exact hg i i.property
        · exact H.one_mem
      rw [h.across i q hq]
      exact H.mul_mem (H.inv_mem (e c)) (e b)

theorem Reads.one_label (h : C.Reads δ g) (i : ι) (p : Path x y)
    (hc : range p ⊆ C.U ∪ C.N i) : ∃ n : ℤ, g i ^ n = basedPath δ p := by
  apply Subgroup.mem_zpowers_iff.mp
  apply h.generated _ {i} (by simp [Subgroup.mem_zpowers]) p
  intro z hz
  exact (hc hz).imp_right fun e => ⟨i,rfl,e⟩

theorem Reads.surjective (h : C.Reads δ g) : Surjective (FreeGroup.lift g) := by
  intro z
  obtain ⟨p,rfl⟩ := basedPath_surjective δ z
  have hm (i : ι) (_ : i ∈ (univ : Set ι)) : g i ∈ (FreeGroup.lift g).range :=
    ⟨FreeGroup.of i,FreeGroup.lift_apply_of⟩
  apply h.generated _ univ hm p
  intro x _
  exact (C.cover x).imp_right fun ⟨i,e⟩ => ⟨i,mem_univ _,e⟩

theorem Reads.basis [Finite ι] (h : C.Reads δ g) (b : FreeGroup ι ≃* X.π) :
    ∃ e : FreeGroup ι ≃* X.π, ∀ i, e (FreeGroup.of i) = g i := by
  have fi := free_hopfian (b.symm.toMonoidHom.comp (FreeGroup.lift g))
    (b.symm.surjective.comp h.surjective)
  have hi : Injective (FreeGroup.lift g) := fun _ _ he => fi (congrArg b.symm he)
  exact ⟨MulEquiv.ofBijective (FreeGroup.lift g) ⟨hi,h.surjective⟩,fun _ => FreeGroup.lift_apply_of⟩

end CutCover
end Brunnian.Bing
