module

public import Brunnian.Branched.Marked

/-!
# Extending the covering to ordinary surgery

Use the d-fold power map on the single handle over the branch label
and the identity in each of the other lifted handles. Both prescriptions
match the given coordinate identifications, with no framing change on
the boundary. The degree of the global covering is proved by restriction
to a fiber in the common exterior.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set CoverGroups

variable {ι : Type} {D : LinkData ι} {i : ι} {q : V → V} {d : ℕ}

def label (i : ι) : Option (SheetLabel i d) → ι
  | none => i
  | some t => t.2.val

def handleMap (i : ι) (d : ℕ) : Option (SheetLabel i d) → V → V
  | none => normalPower d
  | some _ => id

theorem handle_local (H : Models) (i : ι) (hd : 2 ≤ d) (t : Option (SheetLabel i d)) :
    PieceMap handle ∅ (handleMap i d t) := by
  cases t with
  | none => exact handle_piece complexSheets H.shapes hd
  | some _ => exact identity handle

theorem seam_handleMap (hd : 2 ≤ d) (t : Option (SheetLabel i d))
    {z : V} (hz : z ∈ seam) : handleMap i d t z ∈ seam := by
  cases t with
  | none => exact (seam_cover complexSheets hd).maps hz
  | some _ => exact hz

/-- A covering of the closed surgeries with all handle charts, up to
inward collar adjustments that fix their entire boundaries. -/
structure Ordinary (W : FullSystem D i d q) where
  P : Cover W.F.Y D.Y
  degree : P.Degree d
  exterior : ∀ x ∈ drill handle W.F.Y.pts W.F.v,
    P.f x ∈ drill handle D.Y.pts D.v ∧ D.p (P.f x) = q (W.F.p x)
  e : Option (SheetLabel i d) → V → V
  charts : ∀ t, IsDiff (e t) handle handle ∧ EqOn (e t) id (bd4 handle)
  full : ∀ t z, z ∈ handle →
    P.f (W.F.v t (e t z)) = D.v (label i t) (handleMap i d t z)

theorem Ordinary.seamEq {W : FullSystem D i d q} (C : Ordinary W) (S : Basis.Shapes)
    (t : Option (SheetLabel i d)) {z : V} (hz : z ∈ seam) :
    C.P.f (W.F.v t z) = D.v (label i t) (handleMap i d t z) := by
  have h := C.full t z (Basis.seam_handle hz)
  rwa [(C.charts t).2 (S.handleFace.symm ▸ hz)] at h

namespace FullSystem

variable (W : FullSystem D i d q)

theorem projected (t : Option (SheetLabel i d)) {z : V} (hz : z ∈ seam) :
    q (W.F.u t z) = D.u (label i t) (handleMap i d t z) := by
  cases t with
  | none => exact W.branch.formula z (Basis.seam_cap hz)
  | some t => exact W.lifted.formula t z (Basis.seam_cap hz)

theorem ordinary [Finite ι] [NeZero d] (H : Inputs) : Nonempty (Ordinary W) := by
  obtain ⟨k,_,hk,hk',hkp⟩ := D.in_surgery H.surgery H.standard
  let f := k.f ∘ q ∘ W.F.p
  have hf : SmoothCoverOn d f (drill handle W.F.Y.pts W.F.v) (drill handle D.Y.pts D.v) :=
    ((W.restricted H.shapes).pre W.F.outside).post hk'
  have he (t : Option (SheetLabel i d)) (z : V) (hz : z ∈ bd4 handle) :
      f (W.F.v t z) = D.v (label i t) (handleMap i d t z) := by
    rw [H.shapes.handleFace] at hz
    unfold f
    rw [comp_apply,comp_apply,W.F.surgery.seamEq t z hz,W.projected t hz]
    exact hk _ (seam_handleMap W.branch.order t hz)
  have ho : (drill handle D.Y.pts D.v).Nonempty :=
    ⟨_,hk'.maps D.X.base.property⟩
  have hconn : IsPreconnected (D.Y.pts \ locus D.v ∅) := by
    simpa [locus] using D.Y.isConnected.isPreconnected
  obtain ⟨Q,e,he',hex,hc,_,_,hQ,_⟩ := join H.collars W.F.closed D.closed
    H.shapes.handleMan H.shapes.handleCpt isCompact_empty (empty_subset _) W.F.surgery.old
    D.surgery.old hf (label i) (handleMap i d) (handle_local H.toModels i W.branch.order) he ho hconn
  have hcQ : SmoothCoverOn d Q W.F.Y.pts D.Y.pts := by simpa [locus] using hQ
  obtain ⟨P,hP,hdeg⟩ := hcQ.pointed
  refine ⟨⟨P,hdeg,?_,e,he',?_⟩⟩
  · intro x hx
    rw [hP,hex hx]
    exact ⟨hf.maps hx,hkp ((W.restricted H.shapes).maps (W.F.outside.maps hx))⟩
  · rw [hP]
    exact hc

end FullSystem
end Brunnian.Branched
