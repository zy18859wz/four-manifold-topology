module

public import Brunnian.Basis.Images

/-!
# Removing one operation

The actual surgery diagram on a proper subfamily is recovered by filling
a pair of marked punctures. Its target and all remaining cap embeddings
are unchanged. A spanning system for the smaller problem can then be
extended using the spanning disk in the replacement ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {ι : Type} {s : ℕ} {X N Y : Four} {i : ι} {A : Set ι}

theorem extend_span {C : V → V} {v : A → V → V} (hi : i ∈ A)
    (hc : IsEmb C (disk 4) Y.pts)
    (h₀ : ∃ r, IsEmb r (disk 3) (C '' disk 4) ∧ r '' sphere 2 = v ⟨i,hi⟩ '' belt)
    (h₁ : Spanned (fun j : restSet A i => v (restIncl j) '' belt) (Y.pts \ C '' disk 4)) :
    Spanned (fun j => v j '' belt) Y.pts := by
  classical
  obtain ⟨r,hr,he⟩ := h₀
  obtain ⟨d,hd,hdd,hdv⟩ := h₁
  let a (j : A) := if h : j.val = i then r else d ⟨⟨j.val,h⟩,j.property⟩
  have hf : a ⟨i,hi⟩ = r := by simp [a]
  have ho (j : restSet A i) : a (restIncl j) = d j := by simp [a,restIncl,j.val.property]
  have hs (j : restSet A i) : Disjoint (r '' disk 3) (d j '' disk 3) := by
    refine disjoint_left.mpr ?_
    rintro _ hx ⟨y,hy,rfl⟩
    exact ((hd j).maps hy).2 (hr.maps.image_subset hx)
  refine ⟨a,fun j => ?_, ?_, fun j => ?_⟩
  · rcases selected hi j with rfl | ⟨k,rfl⟩
    · rw [hf]
      exact hr.restrict Subset.rfl (fun _ hx => hc.maps.image_subset (hr.maps hx))
    · rw [ho k]
      exact (hd k).restrict Subset.rfl (fun _ hx => ((hd k).maps hx).1)
  · intro j k hjk
    rcases selected hi j with rfl | ⟨a',rfl⟩ <;>
      rcases selected hi k with rfl | ⟨b',rfl⟩
    · exact (hjk rfl).elim
    · rw [hf,ho b']
      exact hs b'
    · rw [ho a',hf]
      exact (hs a').symm
    · rw [ho a',ho b']
      exact hdd (fun h => hjk (congrArg restIncl h))
  · rcases selected hi j with rfl | ⟨k,rfl⟩
    · rw [hf]
      exact he
    · rw [ho k]
      exact hdv k

namespace Position

variable {u : ι → V → V} {v : A → V → V} {p : V → V} (T : Position N X s u i)
    (hi : i ∈ A) (h : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p)
    (B : Replacement T.S.P Y T.S.D.leftBall (p ∘ T.S.D.left) (v ⟨i,hi⟩))

include h B

theorem reduce [Finite ι] (H : GluingInputs) (hY : Y.Closed) :
    ∃ q, CircleSurgery T.S.Z.pts Y.pts
      (fun j : restSet A i => T.S.W.u j.val) (v ∘ restIncl) q := by
  have old := T.S.W.tubes.subfamily (restSet A i)
  have new := h.new.reindex (rest_injective (i := i))
  have l := H.cut T.S.Z.manifold H.shapes.handleMan H.shapes.handleCpt old
  have r := H.cut Y.manifold H.shapes.capMan H.shapes.capCpt new
  have hb : IsEmb T.S.D.rightBall (disk 4) (int4 (T.rest A)) := by
    refine T.S.D.second.restrict Subset.rfl (fun z hz =>
      l.2 _ (T.S.D.second.maps hz) (fun j hj => ?_))
    exact disjoint_left.mp (T.S.rightOff j.val) ⟨z,hz,rfl⟩ hj
  have hc : IsEmb B.C (disk 4) (int4 (drill cap Y.pts (v ∘ restIncl (i := i)))) := by
    refine B.emb.restrict Subset.rfl (fun z hz =>
      r.2 _ (by rw [closed_int hY]; exact B.emb.maps hz) (fun j hj => ?_))
    exact disjoint_left.mp (T.clear_caps hi h B H.shapes j) ⟨z,hz,rfl⟩ hj
  obtain ⟨q,hq,he⟩ := fill H.attach l.1 r.1 H.shapes.diskMan H.shapes.diskCpt
    hb hc (T.remaining_outside hi h B H.shapes) (by
      intro z hz
      rw [H.shapes.diskFace] at hz
      exact (congrArg p (T.identify_face H.shapes hz).symm).trans (B.boundary _ hz).symm)
  refine ⟨q,old,new,hq,fun j z hz => ?_⟩
  have hmem : T.S.W.u j.val z ∈ T.rightDomain A :=
    ⟨edge_drill old j (H.shapes.handleFace.symm ▸ hz),(T.S.rightMaps j.val (seam_handle hz)).2⟩
  exact (he hmem).trans
    ((congrArg p (T.right j.val (seam_handle hz))).trans (h.seamEq (restIncl j) z hz))

theorem add_disk [Finite ι] (H : GluingInputs) (hY : Y.Closed)
    (hs : Spanned (fun j : restSet A i => v (restIncl j) '' belt) Y.pts) :
    Spanned (fun j => v j '' belt) Y.pts := by
  have hc : IsEmb B.C (disk 4) (int4 Y.pts) := by rw [closed_int hY]; exact B.emb
  refine extend_span hi B.emb B.spans ?_
  apply span_away H hY (h.new.reindex (rest_injective (i := i))) hc _ hs
  exact fun j => (T.clear_caps hi h B H.shapes j).mono_right
    (image_mono (show belt ⊆ cap from fun _ hx => hx.1))

end Position

/-- Induction on the number of product summands. No change of the
given cap parameters, including the zero sections, is permitted. -/
theorem partial_surgery [Finite ι] (P : PositionInputs) (H : GluingInputs)
    (hN : N.Closed) (hs : Subsingleton N.π) (hX : X.Closed) (hY : Y.Closed)
    (h : WithHandles s N.pts X.pts) {u : ι → V → V} (hu : Tubes handle X.pts u)
    (b : FreeGroup ι ≃* X.π) (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    WithHandles (s - Nat.card A) N.pts Y.pts ∧ Spanned (fun j => v j '' belt) Y.pts := by
  induction s generalizing ι X p with
  | zero =>
    have hc := rank P hs hX h b
    have he : IsEmpty ι := by
      by_contra! hn
      exact (Nat.ne_of_gt Nat.card_pos) hc
    have he' : IsEmpty A := ⟨fun j => isEmptyElim j.val⟩
    have hp : IsDiff p X.pts Y.pts := by simpa [drill] using op.outside
    rw [Nat.zero_sub]
    exact ⟨h.post ⟨p,hp⟩,fun j => isEmptyElim j,fun j => isEmptyElim j,
      fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  | succ s ih =>
    rcases isEmpty_or_nonempty A with hA | ⟨⟨i,hi⟩⟩
    · have hp : IsDiff p X.pts Y.pts := by simpa [drill] using op.outside
      rw [show Nat.card A = 0 by simp,Nat.sub_zero]
      exact ⟨h.post ⟨p,hp⟩,fun j => isEmptyElim j,fun j => isEmptyElim j,
        fun j => isEmptyElim j,fun j => isEmptyElim j⟩
    obtain ⟨T⟩ := position P hN hs hX h i hu b hb
    obtain ⟨B⟩ := T.replacement hi op H
    obtain ⟨q,hq⟩ := T.reduce hi op B H hY
    obtain ⟨hw,hd⟩ := ih T.S.closed T.S.rest T.S.W.tubes T.S.W.b T.S.W.rep hq
    rw [← card_restSet hi,Nat.add_sub_add_right]
    exact ⟨hw,T.add_disk hi op B H hY hd⟩

end Brunnian.Basis
