module

public import Brunnian.Library.Pairs
public import Brunnian.Association.Surgery

/-!
# Section 2 with classical hypotheses

The three conditions in Theorem 2.1, the free-basis surgery lemma, the
partner construction, and both versions of the inverse criterion are
independent of any existence assertion about exotic knots.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Set Function Library KnotUnits

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)

include g s d l in
theorem theorem_2_1 {A : Four} (compact : A.Compact) (bd : BoundaryIso A) :
    (IntoJ A ↔ IntoHandle A) ∧
    (IntoHandle A ↔ Diffeomorphic (int4 A.pts) cylinder) :=
  Brunnian.theorem_2_1 (g.essential s d l) compact bd

/-- The subtraction is in ℕ. The connected cover of J₀ has degree one. -/
theorem lemma_2_2_i (c : HandleCalculus) (h : StandardHeights)
    (b : SupportedBoundaryGerm) (r : SmoothReplacement) {A B : Four} {m n : ℕ}
    (p : Cover A B) (hp : p.Degree n) (hB : IsJ m B) :
    IsJ (1 + n*m - n) A :=
  cover_isJ (standard_morse c h (standard_paste b) r) p hp hB

variable {ι : Type} [Finite ι] {k : ℕ} {N J X Y : Four}

include g d in
/-- Any selected subset of a framed free-basis family can be surgered.
The final sum diagram carries the entire surviving family into its first
summand, with its original tubular coordinates. -/
theorem lemma_2_2_ii (e : SupportedBoundaryGerm)
    (hn : N.Closed) (sc : Subsingleton N.π) (hx : X.Closed) (h : IsJ k J)
    (z : IsSum J.pts N.pts X.pts)
    {u : ι → V → V} (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) (A : Set ι)
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    Spanned (fun j => v j '' belt) Y.pts ∧
    ∃ J' : Four, IsJ (k - Nat.card A) J' ∧
    ∃ (q : SumDiagram J'.pts N.pts Y.pts) (W : Basis.Family J' {j // j ∉ A}) (S : Four),
      S.pts = sphere 4 ∧ Basis.ProductPosition S (k - Nat.card A) J' W.u ∧
      (∀ j, Disjoint (q.leftBall '' disk 4) (W.u j '' handle)) ∧
      (∀ j, EqOn (q.left ∘ W.u j) (p ∘ u j.val) handle) ∧
      ∀ j, q.left '' (W.u j '' sphere 1) = p '' (u j.val '' sphere 1) :=
  basis_surgery_in_summand g.replace g.disks e (g.basis d e) hn sc hx h z hu b hb A op

include g d in
theorem lemma_2_2_last (e : SupportedBoundaryGerm) (hX : IsJ k X) (i : ι)
    {u : ι → V → V} (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    {v : {j // j ≠ i} → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : {j // j ≠ i} => u j.val) v p) :
    Diffeomorphic (Y.pts \ p '' (u i '' int4 handle)) handle :=
  basis_surgery_last (g.basis d e) hX i hu b hb op

include g in
theorem lemma_2_3 (c : SmoothCollars) {A : Four}
    (compact : A.Compact) (bd : BoundaryIso A) (h : IntoHandle A) :
    ∃ (B X : Four) (μ ν : V → V), B.Compact ∧ BoundaryIso B ∧
      Marking A μ ∧ Marking B ν ∧ PairProduct A B μ ν X ∧ Diffeomorphic X.pts handle :=
  partner (g.partner c) compact bd h

theorem theorem_2_4
    (u : TubularUniqueness cap belt) (p : PairGeometry)
    (K : Tubed X) (hx : X.pts = sphere 4) :
    HasInverse K ↔ Diffeomorphic K.complement cylinder :=
  Brunnian.theorem_2_4 (p.units u) K hx

theorem theorem_2_4_embedding
    (t : Surfaces) (p : PairGeometry)
    {e : V → V} (he : IsEmb e (sphere 2) (sphere 4)) :
    (∃ (X : Four) (K : Tubed X), X.pts = sphere 4 ∧
      EqOn (K.tube ∘ Stereo.span) e (sphere 2) ∧ HasInverse K) ↔
    Diffeomorphic (sphere 4 \ e '' sphere 2) cylinder :=
  Brunnian.theorem_2_4_embedding (p.units t.tubes) (t.links p.replace) he

end Brunnian.Paper
