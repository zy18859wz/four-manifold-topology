module

public import Brunnian.Appendix.Geometry
public import Mathlib.Topology.Homotopy.Contractible

/-!
# What a homeomorphism of pairs preserves

This file uses the open complement, including for unlabelled links.
Components are recovered from their images as connected subsets of a
finite disjoint union of closed sets.
-/

@[expose] public section

noncomputable section

namespace Brunnian.Appendix

open Set

section Category

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open set categorical *in the ambient space*. -/
def Categorical (A : Set X) : Prop :=
  IsOpen A ∧ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).Nullhomotopic

/-- Normalized Lusternik–Schnirelmann category exactly one. -/
def CategoryOne (X : Type) [TopologicalSpace X] : Prop :=
  ¬ ContractibleSpace X ∧ ∃ A B : Set X, Categorical A ∧ Categorical B ∧ A ∪ B = univ

theorem Categorical.preimage {A : Set Y} (e : X ≃ₜ Y) (h : Categorical A) :
    Categorical (e ⁻¹' A) := by
  refine ⟨h.1.preimage e.continuous, ?_⟩
  have h' := (h.2.comp_left ((⟨e, e.continuous⟩ : C(X, Y)).restrictPreimage A)).comp_right
    (⟨e.symm, e.symm.continuous⟩ : C(Y, X))
  convert h' using 1
  ext x
  exact (e.symm_apply_apply x.val).symm

theorem CategoryOne.pull (e : X ≃ₜ Y) (h : CategoryOne Y) : CategoryOne X := by
  obtain ⟨h0, A, B, hA, hB, cover⟩ := h
  refine ⟨mt e.contractibleSpace_iff.mp h0, e ⁻¹' A, e ⁻¹' B,
    hA.preimage e, hB.preimage e, ?_⟩
  rw [← preimage_union, cover, preimage_univ]

theorem categoryOne_iff (e : X ≃ₜ Y) : CategoryOne X ↔ CategoryOne Y :=
  ⟨CategoryOne.pull e.symm, CategoryOne.pull e⟩

end Category

/-- A connected set in a finite disjoint union of closed sets lies in one member. -/
theorem subset_member_of_connected {X ι : Type} [TopologicalSpace X] [Finite ι]
    {C : ι → Set X} (hc : ∀ i, IsClosed (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    {s : Set X} (hs : IsConnected s) (sub : s ⊆ ⋃ i, C i) : ∃ i, s ⊆ C i := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (sub hx)
  let R := ⋃ j : {j // j ≠ i}, C j
  have hR : IsClosed R := isClosed_iUnion_of_finite fun j => hc j
  have hcover : s ⊆ C i ∪ R := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (sub hz)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  refine ⟨i, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨z, _, hzi, hzR⟩ := isPreconnected_closed_iff.mp hs.2 (C i) R
    (hc i) hR hcover ⟨x, hx, hi⟩ ⟨y, hy, (hcover hy).resolve_left hn⟩
  obtain ⟨j, hzj⟩ := mem_iUnion.mp hzR
  exact disjoint_left.mp (hd j.property) hzj hzi

namespace Link

variable {n m : ℕ} {L U : Link n m}

theorem component_connected (L : Link n m) (hn : 1 ≤ n) (i : Fin m) :
    IsConnected (L.component i) := by
  have hr : 1 < Module.rank ℝ (E (n + 1)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n + 1 by omega)
  let _ : ConnectedSpace (S n) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hr 0 zero_le_one)
  exact isConnected_range (L.embedded i).isEmbedding.continuous

theorem component_closed (L : Link n m) (i : Fin m) : IsClosed (L.component i) :=
  (isCompact_range (L.embedded i).isEmbedding.continuous).isClosed

theorem index_unique {i j : Fin m} {x : S (n + 2)}
    (hi : x ∈ L.component i) (hj : x ∈ L.component j) : i = j := by
  by_contra h
  exact disjoint_left.mp (L.disjoint h) hi hj

variable (h : S (n + 2) ≃ₜ S (n + 2)) (hh : h '' L.support = U.support)

include hh in
theorem mem_iff (x : S (n + 2)) : x ∈ L.support ↔ h x ∈ U.support := by
  rw [← hh]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, eq⟩ => h.injective eq ▸ hy⟩

/-- Restrict an arbitrary homeomorphism of pairs to the open complements. -/
def complementHomeomorph (hh : h '' L.support = U.support) :
    L.Complement ≃ₜ U.Complement :=
  h.subtype fun x => not_congr (mem_iff h hh x)

include hh in
theorem permutes_components (hn : 1 ≤ n) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, h '' L.component i = U.component (σ i) := by
  have part : ∀ i, ∃ j, h '' L.component i ⊆ U.component j := by
    intro i
    apply subset_member_of_connected U.component_closed U.disjoint
      ((L.component_connected hn i).image h h.continuous.continuousOn)
    exact (image_mono (subset_iUnion L.component i)).trans hh.subset
  choose p hp using part
  have surj : Function.Surjective p := by
    intro j
    obtain ⟨y, hy⟩ := (U.component_connected hn j).nonempty
    have hs : y ∈ h '' L.support := hh.symm ▸ (mem_iUnion.mpr ⟨j, hy⟩ : y ∈ U.support)
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, index_unique (hp i ⟨x, hi, rfl⟩) hy⟩
  have inj := Finite.injective_iff_surjective.mpr surj
  refine ⟨Equiv.ofBijective p ⟨inj, surj⟩, fun i => (hp i).antisymm ?_⟩
  intro y hy
  have hs : y ∈ h '' L.support := hh.symm ▸ (mem_iUnion.mpr ⟨p i, hy⟩ : y ∈ U.support)
  obtain ⟨x, hx, rfl⟩ := hs
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have eq : j = i := inj (index_unique (hp j ⟨x, hj, rfl⟩) hy)
  exact ⟨x, eq ▸ hj, rfl⟩

end Link
end Brunnian.Appendix

