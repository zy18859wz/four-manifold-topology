module

public import Brunnian.Paper.SectionTwo
public import Brunnian.Basis.Simultaneous

/-!
# Lemma 2.2(ii) with explicit simultaneous product charts

Every remaining circle is displayed as a product fiber in its own
punctured product. The punctured products are pairwise disjoint and
miss the entire punctured copy of the given simply connected summand.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Set Function Library Basis.SummandCharts

variable (g : Geometry) (d : Doubles)
    {ι : Type} [Finite ι] {k : ℕ} {N J X Y : Four}

include g d in
theorem lemma_2_2_product (e : SupportedBoundaryGerm)
    (hn : N.Closed) (sc : Subsingleton N.π) (hx : X.Closed) (h : IsJ k J)
    (z : IsSum J.pts N.pts X.pts)
    {u : ι → V → V} (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) (A : Set ι)
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    Spanned (fun j => v j '' belt) Y.pts ∧
    ∃ J' : Four, IsJ (k - Nat.card A) J' ∧
    ∃ (q : SumDiagram J'.pts N.pts Y.pts) (C : {j // j ∉ A} → ProductChart),
      Pairwise (fun i j => Disjoint (C i).region (C j).region) ∧
      ∀ i, (C i).Displays Y.pts (p ∘ u i.val) ∧
        Disjoint (q.right '' (N.pts \ q.rightBall '' int4 (disk 4))) (C i).region ∧
        ∃ y ∈ product13, productCircle y ⊆ (C i).piece ∧
          (C i).f '' productCircle y = p '' (u i.val '' sphere 1) := by
  obtain ⟨span,T,ht,q,W,S,_,z',off,eq,_⟩ :=
    lemma_2_2_ii g d e hn sc hx h z hu b hb A op
  obtain ⟨C,pair,display⟩ := attached_product_circles (v := fun i => p ∘ u i.val)
    g.disks ht.1 W.tubes z' q off eq
  refine ⟨span,T,ht,q,C,pair,fun i => ?_⟩
  obtain ⟨w,free,y,hy,sub,im⟩ := display i
  exact ⟨w,free,y,hy,sub,im.trans (image_comp p (u i.val) _)⟩

end Brunnian.Paper
