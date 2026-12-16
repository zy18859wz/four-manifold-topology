module

public import Brunnian.Library.Handles
public import Brunnian.Marked.Main

/-!
# Exchanging the same two marked summands

The commutativity move can be made in place. In particular the
cofinality argument can reuse the very same two markings. The last
two results supply layouts and marked products for every finite
index type, including the empty type.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked
open Set Function

/-- Use the shell coordinate swap on the same ambient manifold. Identity on
the two pieces keeps the original marked copies with no new marking choice. -/
theorem exchange_in_place {A B H : Four} {μ ν : V → V} (motion : OrderedBalls)
    (d : PairDiagram A B μ ν H) :
    ∃ e : PairDiagram B A ν μ H, e.first = d.second ∧ e.second = d.first ∧
      EqOn e.shell d.shell seam := by
  let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  obtain ⟨h,hd,fixed,hole⟩ := move_holes motion binary binary e
  have sh := on_shell e binary.tubes hd hole
  rw [binary_shell] at sh
  have swapped : (d.shell ∘ h) '' pairShell = d.shell '' pairShell := by
    rw [image_comp,sh.image]
  have out : EqOn (d.shell ∘ h) d.shell seam :=
    fun _ hx => congrArg d.shell (fixed hx)
  have left : EqOn (h ∘ leftHole) rightHole handle := by
    rw [← binary_left,← binary_right]
    exact hole false
  have right : EqOn (h ∘ rightHole) leftHole handle := by
    rw [← binary_left,← binary_right]
    exact hole true
  refine ⟨⟨d.rightMark,d.leftMark,d.shell ∘ h,d.second,d.first,
    d.shellEmb.comp sh.toIsEmb,d.secondEmb,d.firstEmb,
    (image_congr out).trans d.outer,d.disjoint.symm,?_,?_,?_,?_,?_⟩,rfl,rfl,out⟩
  · rw [swapped]
    exact d.rightFree
  · rw [swapped]
    exact d.leftFree
  · intro x hx
    exact (d.rightSeam x hx).trans
      (congrArg d.shell (left (Partner.seam_sub (d.rightMark.maps hx)))).symm
  · intro x hx
    exact (d.leftSeam x hx).trans
      (congrArg d.shell (right (Partner.seam_sub (d.leftMark.maps hx)))).symm
  · rw [swapped, union_assoc, union_comm (d.second '' B.pts), ← union_assoc]
    exact d.cover

/-- The manuscript's exact common marking variant yields the same cofinality
under the hypotheses on geometry, collars and smoothing. -/
theorem cofinal_same_marking (g : Library.Geometry) (s : Library.Smoothing)
    {A : Four} (ca : A.Compact) (ba : BoundaryIso A) (h : IntoHandle A) :
    ∃ H : Four, H.pts = handle ∧ CofinalHandles H A := by
  let P := g.regroup s
  obtain ⟨B, H, μ, ν, _, d, a, cb, _, model, ha, bi, _⟩ := partner_marked P.partner ca ba h
  obtain ⟨e,_,_,_⟩ := exchange_in_place (standard_ordered_balls g.disks) d
  obtain ⟨b, t, F, u, hf, hout, hin⟩ := Partner.right_side P model e
  have std := P.partner.standard
  refine ⟨H,model,?_⟩
  intro C hc hc'
  obtain ⟨D,hd⟩ := P.partner.collars ca d.leftMark (-(1/2)) (1/8)
    (by norm_num) (by norm_num) C hc hc'
  have p := Partner.regroup std u hout hin D d.leftMark d.rightMark hf
  obtain ⟨j,hj,eq⟩ := Partner.embed_pair std P.partner.openInteriors P.partner.excision
    P.glue ca cb (Partner.handle_compact std model) ba d p
  refine ⟨j, hj, ?_, ?_⟩
  · apply Partner.iso_after j a bi
    apply Partner.same_iso D.core _ _ D.core_iso
    rw [ha] at eq
    exact eq.symm
  · intro x hx
    have hx' := inside_subset (hc' hx)
    exact ⟨_,d.firstEmb.maps hx',(eq hx').trans (hd hx)⟩

/-- Arbitrary finite layouts exist by expanding one slot of the binary
layout. No layout existence hypothesis is necessary. -/
theorem layout_fin (n : ℕ) : Nonempty (Layout (Fin n)) := by
  induction n with
  | zero =>
    exact ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨L⟩ := ih
    have one : Fintype.card (Others false) = 1 := by decide
    have e : Nonempty (Fin (n+1) ≃ Fin n ⊕ Others false) :=
      Fintype.card_eq.mp (by rw [Fintype.card_sum, Fintype.card_fin,Fintype.card_fin,one])
    exact ⟨(binary.expand false L).reindex e.some⟩

theorem all_finite_products (g : Library.Geometry) {ι : Type} [Finite ι] (A : ι → Entry) :
    ∃ (L : Layout ι) (X : Four), Nonempty (Diagram A L.holes X) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨L⟩ := layout_fin (Fintype.card ι)
  exact ⟨_,construct (standard_filling g.replace) A (L.reindex (Fintype.equivFin ι))⟩

end Brunnian.Marked
