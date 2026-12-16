module

public import Brunnian.Association.Families

/-!
# Product position in the displayed J summand

A single sum diagram now serves two purposes. It displays the product
summand and identifies, in the given ambient manifold, all the marked
tubes of a product-position family in that summand. The actual outside
map of the supplied surgery is retained on each surviving solid tube.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Association

variable {ι : Type} [Finite ι] {s : ℕ} {N J X Y : Four}

theorem Basis.position_in_first (H : Basis.PositionInputs) (R : Basis.RoundModel)
    (hn : N.Closed) (sc : Subsingleton N.π) (hx : X.Closed) (h : IsJ s J)
    (d : IsSum J.pts N.pts X.pts) (w : WithHandles s N.pts X.pts)
    (U : Basis.Family X ι) :
    ∃ (q : SumDiagram J.pts N.pts X.pts) (W : Basis.Family J ι),
      Basis.ProductPosition R.S s J W.u ∧
      (∀ j, Disjoint (q.leftBall '' disk 4) (W.u j '' handle)) ∧
      ∀ j, EqOn (q.left ∘ W.u j) (U.u j) handle := by
  have hj : WithHandles s R.S.pts J.pts := by rw [R.pts]; exact h.2
  obtain ⟨F⟩ := Basis.construct H R.sc h.1 hj (Basis.rank H sc hx w U.b)
  obtain ⟨t⟩ := d
  obtain ⟨T⟩ := MarkedSide.choose_side H h.1 t F
  obtain ⟨L,e⟩ := T.align H hn sc h.1 hx w U
  exact ⟨L.d,L.W,Basis.product_position H R.closed R.sc h.1 hj L.W.tubes L.W.b L.W.rep,L.off,e⟩

/-- Lemma 2.2(ii). The same diagram displays the final connected sum
and the positions of all surviving circles. Equality on their solid
tubes includes the actual normal parameters. The reparametrizations
within product position carry the core onto itself. -/
theorem basis_surgery_in_summand (r : SmoothReplacement) (D : Disks.Parametrized)
    (g : SupportedBoundaryGerm) (H : BasisInputs) (hn : N.Closed) (sc : Subsingleton N.π)
    (hx : X.Closed) (h : IsJ s J) (d : IsSum J.pts N.pts X.pts)
    {u : ι → V → V} (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) (A : Set ι)
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    Spanned (fun j => v j '' belt) Y.pts ∧
    ∃ J' : Four, IsJ (s - Nat.card A) J' ∧
    ∃ (q : SumDiagram J'.pts N.pts Y.pts) (W : Basis.Family J' {j // j ∉ A}) (S : Four),
      S.pts = sphere 4 ∧ Basis.ProductPosition S (s - Nat.card A) J' W.u ∧
      (∀ j, Disjoint (q.leftBall '' disk 4) (W.u j '' handle)) ∧
      (∀ j, EqOn (q.left ∘ W.u j) (p ∘ u j.val) handle) ∧
      ∀ j, q.left '' (W.u j '' sphere 1) = p '' (u j.val '' sphere 1) := by
  have cy := H.closed op hx
  obtain ⟨⟨J',h',d'⟩,span,_⟩ := basis_surgery_sum r D g H hn sc hx h d hu b hb A op
  obtain ⟨t,c,k⟩ := Basis.survivors H.surgery cy hu b hb op
  have w := (withHandles_iff_sum r D g hn cy).mpr ⟨J',h',d'⟩
  obtain ⟨R⟩ := H.gluing.round
  let U : Basis.Family Y {j // j ∉ A} := ⟨_,t,c,k⟩
  obtain ⟨q,W,pos,off,eq⟩ := Basis.position_in_first H.position R hn sc cy h' d' w U
  refine ⟨span,J',h',q,W,R.S,R.pts,pos,off,eq,fun j => ?_⟩
  rw [← image_comp,image_congr ((eq j).mono Basis.core_subset)]
  exact image_comp p (u j.val) (sphere 1)

end Brunnian
