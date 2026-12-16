module

public import Brunnian.Cyclic.LiftedFraming
public import Brunnian.Branched.Source

/-!
# Full inverse images for the surgery cover

The branch handle and each nonbranch handle exhaust all the sheets over
their base handles, including the seam. The deck degrees at a single
point determine the answer on the whole connected handle.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CoverGroups Branched

namespace BranchedLink
variable {ι : Type} [DecidableEq ι] {D : LinkData ι}
    {b : FreeGroup ι ≃* D.X.π} {i : ι} {d : ℕ} [NeZero d] (B : BranchedLink D b i d)

theorem surgery_cover_full (P : Cover B.F.Y D.Y) (hd : P.Degree d)
    (H : HandleFacts) {u v p : V → V} (op : Surgery B.F.Y.pts B.Λ.Y.pts u v p)
    (he : ∀ z ∈ handle, P.f (u z) = D.v i (normalPower d z))
    (ho : ∀ t, ∃ w : V → V, IsDiff w handle handle ∧ EqOn w id (bd4 handle) ∧
      ∀ z ∈ handle, P.f (B.F.v (some t) (w z)) = D.v t.2.val z) :
    (∀ x ∈ B.F.Y.pts, P.f x ∈ D.v i '' handle ↔ x ∈ u '' handle) ∧
    (∀ k : {k // k ≠ i}, ∀ x ∈ B.F.Y.pts,
      P.f x ∈ D.v k.val '' handle ↔ ∃ j, x ∈ B.F.v (some (j,k)) '' handle) := by
  have hP := SmoothCoverOn.of_cover P hd
  constructor
  · intro x hx
    have hc := handle_cover complexSheets B.model.order
    refine ⟨saturated_square hP hc (D.surgery.old.maps i) (Basis.into_region op.emb).maps
      op.emb.inj (fun z hz => he z hz) x hx,?_⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨_,hc.maps hz,(he z hz).symm⟩
  · intro k x hx
    choose w hw _ hw' using ho
    obtain ⟨T,hT⟩ := H.model
    have conn : IsConnected handle := hT ▸ T.isConnected
    obtain ⟨z,hz⟩ := conn.nonempty
    let l (j : ZMod d) := B.F.v (some (j,k)) ∘ w (j,k)
    have h : Lifts d P.f handle B.F.Y.pts (D.v k.val) l := by
      refine Lifts.complete hP conn.isPreconnected (Basis.into_region (D.surgery.old.emb _))
        (fun j => (Basis.into_region (B.F.surgery.old.emb _)).comp (hw (j,k)).toIsEmb)
        (fun j _ hz => hw' (j,k) _ hz) hz ?_
      intro j m h
      by_contra ne
      have dif : some (j,k) ≠ some (m,k) := fun e => ne (congrArg Prod.fst (Option.some.inj e))
      exact disjoint_left.mp (B.F.surgery.old.disjoint dif)
        ⟨_,(hw (j,k)).maps hz,rfl⟩ ⟨_,(hw (m,k)).maps hz,h.symm⟩
    refine (h.full x hx).trans (exists_congr (fun j => ?_))
    rw [show l j '' handle = B.F.v (some (j,k)) '' handle from by
      rw [show l j = _ from rfl,image_comp,(hw (j,k)).image]]

end BranchedLink
end Brunnian
