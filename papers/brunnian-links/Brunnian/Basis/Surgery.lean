module

public import Brunnian.Basis.Remaining
public import Brunnian.Essential.Reduction

/-!
# Lemma 2.2(ii) and the reverse-surgery direction of Proposition 3.1

Arbitrary finite label sets and arbitrary subsets of operated circles.
The belt disks and residual product positions refer to the actual target.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

/-- Classical inputs for the surgery calculation. None is a recognition
theorem for either the resulting manifold or a system of belt spheres. -/
structure BasisInputs : Prop where
  position : Basis.PositionInputs
  gluing : Basis.GluingInputs
  surgery : SurgeryInputs
  closed : ClosedSurgery

variable {ι : Type} [Finite ι] {s : ℕ} {X N Y : Four}

namespace Basis

omit [Finite ι] in
theorem drill_univ (H M : Region) (u : ι → V → V) :
    drill H M (fun j : (univ : Set ι) => u j.val) = drill H M u := by
  ext x
  simp [mem_drill]

omit [Finite ι] in
theorem all_ops {u v : ι → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts u v p) :
    CircleSurgery X.pts Y.pts (fun j : (univ : Set ι) => u j.val)
      (fun j => v j.val) p := by
  refine ⟨op.old.subfamily univ,op.new.subfamily univ,?_,fun j => op.seamEq j.val⟩
  rw [drill_univ,drill_univ]
  exact op.outside

/-- Full surgery requires no further computation of the target group. -/
theorem full_surgery (P : PositionInputs) (H : GluingInputs) (hN : N.Closed)
    (hs : Subsingleton N.π) (hX : X.Closed) (hY : Y.Closed)
    (h : WithHandles s N.pts X.pts) {u v : ι → V → V} {p : V → V}
    (b : FreeGroup ι ≃* X.π) (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    (op : CircleSurgery X.pts Y.pts u v p) :
    Diffeomorphic N.pts Y.pts ∧ Spanned (fun j => v j '' belt) Y.pts := by
  have hc := rank P hs hX h b
  obtain ⟨hw,d,hd,hdd,he⟩ :=
    partial_surgery P H hN hs hX hY h op.old b hb (all_ops op)
  rw [Nat.card_congr (Equiv.Set.univ ι),hc,Nat.sub_self] at hw
  exact ⟨hw,fun j => d ⟨j,mem_univ j⟩,fun j => hd _,
    fun _ _ hj => hdd (fun e => hj (congrArg Subtype.val e)),fun j => he ⟨j,mem_univ j⟩⟩

end Basis

/-- Lemma 2.2(ii), including disjoint spanning disks for all the belt
spheres and simultaneous product position of the surviving circles. -/
theorem basis_surgery (H : BasisInputs) (hN : N.Closed) (hs : Subsingleton N.π)
    (hX : X.Closed) (h : WithHandles s N.pts X.pts) {u : ι → V → V}
    (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) (A : Set ι)
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    WithHandles (s - Nat.card A) N.pts Y.pts ∧ Spanned (fun j => v j '' belt) Y.pts ∧
    Basis.ProductPosition N (s - Nat.card A) Y (fun j : {j // j ∉ A} => p ∘ u j.val) := by
  have hY := H.closed op hX
  obtain ⟨hw,hd⟩ := Basis.partial_surgery H.position H.gluing hN hs hX hY h hu b hb op
  obtain ⟨ht,c,hc⟩ := Basis.survivors H.surgery hY hu b hb op
  exact ⟨hw,hd,Basis.product_position H.position hN hs hY hw ht c hc⟩

/-- The reverse surgery on all components recovers the simply connected
summand and makes every new belt sphere part of a simultaneous unlink. -/
theorem basis_surgery_all (H : BasisInputs) (hN : N.Closed) (hs : Subsingleton N.π)
    (hX : X.Closed) (h : WithHandles s N.pts X.pts) {u v : ι → V → V} {p : V → V}
    (b : FreeGroup ι ≃* X.π) (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    (op : CircleSurgery X.pts Y.pts u v p) :
    Diffeomorphic N.pts Y.pts ∧ Spanned (fun j => v j '' belt) Y.pts :=
  Basis.full_surgery H.position H.gluing hN hs hX (H.closed op hX) h b hb op

theorem basis_surgery_all_j (H : BasisInputs) (hX : IsJ s X)
    {u v : ι → V → V} {p : V → V}
    (b : FreeGroup ι ≃* X.π) (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    (op : CircleSurgery X.pts (sphere 4) u v p) : Spanned (fun j => v j '' belt) (sphere 4) := by
  obtain ⟨M⟩ := H.gluing.round
  have hw : WithHandles s M.S.pts X.pts := M.pts.symm ▸ hX.2
  rw [← M.pts] at op ⊢
  exact (basis_surgery_all H M.closed M.sc hX.1 hw b hb op).2

/-- All but one surgery followed by drilling the surviving tube. In
particular, the supplied rank need not be definitionally the cardinality
of the indexing type. -/
theorem basis_surgery_last (H : BasisInputs) (hX : IsJ s X) (i : ι)
    {u : ι → V → V} (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    {v : {j // j ≠ i} → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : {j // j ≠ i} => u j.val) v p) :
    Diffeomorphic (Y.pts \ p '' (u i '' int4 handle)) handle := by
  obtain ⟨M⟩ := H.gluing.round
  have hw : WithHandles s M.S.pts X.pts := M.pts.symm ▸ hX.2
  have hY := H.closed op hX.1
  let A : Set ι := {j | j ≠ i}
  obtain ⟨hr,_⟩ := Basis.partial_surgery (A := A)
    H.position H.gluing M.closed M.sc hX.1 hY hw hu b hb op
  have hc := Basis.rank H.position M.sc hX.1 hw b
  have he : Nat.card A + 1 = Nat.card ι := Basis.card_rest i
  rw [show s - Nat.card A = 0 + 1 by omega] at hr
  obtain ⟨ht,c,hc'⟩ := Basis.survivors (A := A) H.surgery hY hu b hb op
  let k : {j // j ∉ A} := ⟨i,fun h => h rfl⟩
  obtain ⟨T⟩ := Basis.position H.position M.closed M.sc hY hr k ht c hc'
  have hd := T.last H.gluing M.pts hY ht
  change Diffeomorphic (Y.pts \ (p ∘ u i) '' int4 handle) handle at hd
  rwa [image_comp] at hd

theorem lastBasisSurgery (H : BasisInputs) : LastBasisSurgery := by
  intro s n X Y hX i u hu b hb v p op
  exact basis_surgery_last H hX i hu b hb op

end Brunnian
