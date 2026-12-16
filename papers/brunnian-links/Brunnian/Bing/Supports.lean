module

public import Brunnian.Bing.Clasp
public import Mathlib.Topology.Separation.Regular

/-!
# Simultaneous supports for corner rounding

Separate the two compact bodies first, including their product handles.
Then shrink the neighborhoods of the attaching circles inside those
open sets, missing the whole solid axis tube and both branches of the
two projected crossings even on the closures of the neighborhoods.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

structure Supports (P : Parameters) (D : Disks) (U : Fin 2 → Region) : Prop where
  opened : ∀ i, IsOpen (U i)
  around : ∀ i, P.joints D i ⊆ U i
  axis : ∀ i, Disjoint (closure (U i)) (Round.h '' handle)
  clasp : ∀ i, Disjoint (closure (U i)) (P.guard D)
  apart : Pairwise fun i j =>
    Disjoint (P.raw D i ∪ closure (U i)) (P.raw D j ∪ closure (U j))

namespace Parameters
variable (P : Parameters) (D : Disks)

theorem compact_joints (i : Fin 2) : IsCompact (P.joints D i) := by
  have comp {s : ℝ} (hs : s^2 = 1) :
      IsCompact ((P.central D i ∘ panel s) '' sphere 1) :=
    compact_circle.image_of_continuousOn (((P.attached D i).front.bridge.comp
      (panel_emb hs)).smooth.mono (sphere_disk_subset 1)).continuousOn
  exact (comp (by norm_num)).union (comp (by norm_num))

theorem neighborhoods :
    ∃ A : Fin 2 → Region, (∀ i, IsOpen (A i)) ∧ (∀ i, P.raw D i ⊆ A i) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  obtain ⟨A,B,ha,hb,ea,eb,h⟩ := normal_separation (P.raw_compact D 0).isClosed
    (P.raw_compact D 1).isClosed (P.raw_apart D (by decide))
  refine ⟨fun i => if i = 0 then A else B,?_,?_,?_⟩
  · intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact ha
    · exact hb
  · intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact ea
    · exact eb
  · intro i j hij
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm

theorem supports (std : HandleFacts) (face : bd4 cap = seam)
    (W : Fin 2 → Region) (hw : ∀ i, IsOpen (W i)) (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ U : Fin 2 → Region, Supports P D U ∧ ∀ i, closure (U i) ⊆ W i := by
  obtain ⟨A,ha,ea,sep⟩ := P.neighborhoods D
  let B := (Round.h '' handle) ∪ P.guard D
  have hc : IsClosed B := ((std.compact.image_of_continuousOn
    Round.h_emb.smooth.continuousOn).union (P.compact_guard D)).isClosed
  have h (i : Fin 2) : P.joints D i ⊆ A i ∩ W i ∩ Bᶜ := by
    intro x hx
    have hr := P.joints_in D i hx
    refine ⟨⟨ea i (P.rim_in D i hr),hj i hx⟩,?_⟩
    rintro (ht|hg)
    · exact disjoint_left.mp (P.rim_clear D i face) hr ht
    · exact disjoint_left.mp (P.off_guard D i) hx hg
  choose U hu he hs using fun i => normal_exists_closure_subset
    (P.compact_joints D i).isClosed (((ha i).inter (hw i)).inter hc.isOpen_compl) (h i)
  have sub (i : Fin 2) : P.raw D i ∪ closure (U i) ⊆ A i :=
    union_subset (ea i) (fun _ hx => (hs i hx).1.1)
  exact ⟨U,⟨hu,he,
    fun i => disjoint_left.mpr fun _ hx hy => (hs i hx).2 (Or.inl hy),
    fun i => disjoint_left.mpr fun _ hx hy => (hs i hx).2 (Or.inr hy),
    fun i j hij => (sep hij).mono (sub i) (sub j)⟩,fun i _ hx => (hs i hx).1.2⟩

end Parameters

/-- The same rounding moves the piecewise surface and the region it
bounds. The field stating regularity has no ball type assumption. -/
structure Rounding (P : Parameters) (D : Disks) where
  U : Fin 2 → Region
  support : Supports P D U
  H : ∀ i, Motion false (meridianSphere (P.θ i)) (meridianSphere (P.θ i) \ U i)
  rounded : ∀ i, Rounded (P.front i) (P.back i) (P.central D i) (H i)

namespace Parameters
variable (P : Parameters) (D : Disks)

theorem rounding_within (std : HandleFacts) (face : bd4 cap = seam) (T : Straightening)
    (W : Fin 2 → Region) (hw : ∀ i, IsOpen (W i)) (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ R : Rounding P D, ∀ i, closure (R.U i) ⊆ W i := by
  obtain ⟨U,hu,sub⟩ := P.supports D std face W hw hj
  choose H h using fun i => T ⟨_,turnIn_diff _⟩ (P.attached D i) (hu.opened i) (hu.around i)
  exact ⟨⟨U,hu,H,h⟩,sub⟩

theorem rounding (std : HandleFacts) (face : bd4 cap = seam) (T : Straightening) :
    Nonempty (Rounding P D) :=
  let h := P.rounding_within D std face T (fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => subset_univ _)
  ⟨h.choose⟩

end Parameters
end Brunnian.Bing
