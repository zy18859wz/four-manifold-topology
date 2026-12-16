module

public import Brunnian.Basis.Summands

/-!
# A basis realized in the summands

A direct construction by induction. One tube lies over a point in the
S³ factor of the first summand. All other tubes lie in the punctured
remaining summand. The generator calculations use based van Kampen.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {ι : Type} {s : ℕ} {X Z N : Four}

/-- A disjoint family of framed circles realizing a free basis. -/
structure Family (X : Four) (ι : Type) where
  u : ι → V → V
  tubes : Tubes handle X.pts u
  b : FreeGroup ι ≃* X.π
  rep : ∀ j, Represents X (u j) (b (FreeGroup.of j))

/-- A decomposition with a distinguished product circle and a family in
the remainder. Both punctures miss all of the prescribed solid tubes. -/
structure Split (N X : Four) (s : ℕ) (i : ι) where
  P : ProductModel
  Z : Four
  closed : Z.Closed
  rest : WithHandles s N.pts Z.pts
  W : Family Z {j // j ≠ i}
  D : SumDiagram product13 Z.pts X.pts
  leftOff : Disjoint (D.leftBall '' disk 4) (P.t '' handle)
  rightOff : ∀ j, Disjoint (D.rightBall '' disk 4) (W.u j '' handle)

namespace Split

variable {i : ι} (S : Split N X s i)

theorem leftMaps : MapsTo S.P.t handle (product13 \ S.D.leftBall '' int4 (disk 4)) :=
  avoids (into_region S.P.emb) S.leftOff

theorem rightMaps (j : {j // j ≠ i}) :
    MapsTo (S.W.u j) handle (S.Z.pts \ S.D.rightBall '' int4 (disk 4)) :=
  avoids (into_region (S.W.tubes.emb j)) (S.rightOff j)

theorem leftEmb : IsEmb (S.D.left ∘ S.P.t) handle X.pts :=
  S.D.inl.comp ((into_region S.P.emb).restrict Subset.rfl S.leftMaps)

theorem rightEmb (j : {j // j ≠ i}) : IsEmb (S.D.right ∘ S.W.u j) handle X.pts :=
  S.D.inr.comp ((into_region (S.W.tubes.emb j)).restrict Subset.rfl (S.rightMaps j))

theorem across {x y : V} (hx : x ∈ S.P.t '' handle)
    (hy : y ∈ S.Z.pts \ S.D.rightBall '' int4 (disk 4)) : S.D.left x ≠ S.D.right y := by
  intro e
  obtain ⟨z,hz,hxz,_⟩ := (S.D.overlap _ (S.leftMaps.image_subset hx) _ hy).mp e
  exact disjoint_left.mp S.leftOff ⟨z,sphere_disk 3 hz,hxz⟩ hx

open Classical in
def family (j : ι) : V → V :=
  if h : j = i then S.D.left ∘ S.P.t else S.D.right ∘ S.W.u ⟨j,h⟩

theorem first : S.family i = S.D.left ∘ S.P.t := by simp [family]

theorem other (j : {j // j ≠ i}) : S.family j.val = S.D.right ∘ S.W.u j := by
  simp [family, j.property]

theorem across_disjoint (j : {j // j ≠ i}) :
    Disjoint (S.family i '' handle) (S.family j.val '' handle) := by
  rw [S.first,S.other j]
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  exact S.across ⟨x,hx,rfl⟩ (S.rightMaps j hy) h.symm

theorem tubes (hX : X.Closed) : Tubes handle X.pts S.family := by
  constructor
  · intro j
    rw [show int4 X.pts = X.pts from Body.int_eq_of_closed hX]
    by_cases hj : j = i
    · rw [hj,S.first]
      exact S.leftEmb
    · rw [S.other ⟨j,hj⟩]
      exact S.rightEmb _
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      exact S.across_disjoint ⟨k,hjk.symm⟩
    by_cases hk : k = i
    · subst k
      exact (S.across_disjoint ⟨j,hj⟩).symm
    let a : {j // j ≠ i} := ⟨j,hj⟩
    let b : {j // j ≠ i} := ⟨k,hk⟩
    change Disjoint (S.family a.val '' handle) (S.family b.val '' handle)
    rw [S.other a, S.other b]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have he : S.W.u b y = S.W.u a x :=
      S.D.inr.inj (S.rightMaps b hy) (S.rightMaps a hx) e
    exact disjoint_left.mp (S.W.tubes.disjoint (show a ≠ b from
      fun h => hjk (congrArg Subtype.val h))) ⟨x,hx,rfl⟩ ⟨y,hy,he⟩

theorem marked (H : SumGroups) (hX : X.Closed) :
    ∃ b : FreeGroup ι ≃* X.π, ∀ j, Represents X (S.family j) (b (FreeGroup.of j)) := by
  obtain ⟨A,B,l,r,a,b,hA,hB,hl,hr,bl,br,ha,hb,hpush⟩ :=
    H S.P.P S.Z X S.P.closed S.closed hX S.P.pts rfl S.D
  obtain ⟨c,hc,hj⟩ := free_sum hpush i (S.P.e.trans (l.equiv bl).symm)
    (S.W.b.trans (r.equiv br).symm)
  refine ⟨c, fun j => ?_⟩
  by_cases h : j = i
  · rw [h,S.first,hc,← ha]
    exact (through_puncture l hl bl S.P.generator
      (by rw [hA]; exact S.leftMaps.mono_left core_subset)).map a
  · let k : {j // j ≠ i} := ⟨j,h⟩
    change Represents X (S.family k.val) (c (FreeGroup.of k.val))
    rw [S.other k, hj k, ← hb]
    exact (through_puncture r hr br (S.W.rep k)
      (by rw [hB]; exact (S.rightMaps k).mono_left core_subset)).map b

end Split

variable [Finite ι]

theorem make_split (H : PositionInputs) (i : ι) (P : ProductModel)
    (hZ : Z.Closed) (hr : WithHandles s N.pts Z.pts)
    (W : Family Z {j // j ≠ i}) (D : SumDiagram product13 Z.pts X.pts) :
    Nonempty (Split N X s i) := by
  have ht : Tubes handle P.P.pts (fun _ : Unit => P.t) := by
    rw [P.pts]
    exact ⟨fun _ => P.emb, fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨f,hf,h₁⟩ := H.moveBall P.closed ht (c := D.leftBall) (by rw [P.pts]; exact D.first)
  obtain ⟨g,hg,h₂⟩ := H.moveBall hZ W.tubes D.second
  rw [P.pts] at hf
  obtain ⟨E,hl,hr'⟩ := move_balls D hf hg
  exact ⟨⟨P, Z, hZ, hr, W, E, by rw [hl]; exact h₁ (), by rw [hr']; exact h₂⟩⟩

/-- Construct a family for every indexing of the correct cardinality.
In particular, the inductive step needs no separate assumption that the
complementary free group has a basis represented by suitable tubes. -/
theorem construct (H : PositionInputs) (hN : Subsingleton N.π)
    (hX : X.Closed) (h : WithHandles s N.pts X.pts) (hc : Nat.card ι = s) :
    Nonempty (Family X ι) := by
  induction s generalizing ι X with
  | zero =>
    have hi : IsEmpty ι := by
      by_contra! hn
      exact (Nat.ne_of_gt Nat.card_pos) hc
    obtain ⟨a,_,ha⟩ := Emb.of_diffeomorphic N X h
    obtain ⟨b⟩ := trivial_basis (ι := ι) hN
    exact ⟨⟨fun i => isEmptyElim i, ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
      b.trans (a.equiv ha), fun i => isEmptyElim i⟩⟩
  | succ s ih =>
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card ι by omega)).1
    obtain ⟨Z,hZ,hr,⟨D⟩⟩ := h
    have hrank := card_rest i
    obtain ⟨W⟩ := ih (ι := {j // j ≠ i}) hZ hr (by omega)
    obtain ⟨P⟩ := H.product
    obtain ⟨S⟩ := make_split H i P hZ hr W D
    obtain ⟨b,hb⟩ := S.marked H.sums hX
    exact ⟨⟨S.family,S.tubes hX,b,hb⟩⟩

omit [Finite ι] in
/-- Any given free basis has exactly as many members as product summands. -/
theorem rank (H : PositionInputs) (hN : Subsingleton N.π) (hX : X.Closed)
    (h : WithHandles s N.pts X.pts) (b : FreeGroup ι ≃* X.π) :
    Nat.card ι = s := by
  obtain ⟨F⟩ := construct H hN hX h (ι := Fin s) (Nat.card_fin _)
  exact (Nat.card_congr (Equiv.ofFreeGroupEquiv (b.trans F.b.symm))).trans (Nat.card_fin s)

end Brunnian.Basis
