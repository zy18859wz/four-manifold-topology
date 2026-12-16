module

public import Brunnian.Association.Equivalence
public import Brunnian.Links.Recognition

/-! # Basis surgery and recognition with a single displayed summing sphere -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {ι : Type} [Finite ι] {N J X Y : Four} {s : ℕ}

/-- Lemma 2.2(ii) with a specified initial copy of J and a single
connected-sum diagram in each of the input and output manifolds. -/
theorem basis_surgery_sum (r : SmoothReplacement) (D : Disks.Parametrized)
    (g : SupportedBoundaryGerm) (H : BasisInputs) (hn : N.Closed) (sc : Subsingleton N.π)
    (hx : X.Closed) (h : IsJ s J) (d : IsSum J.pts N.pts X.pts)
    {u : ι → V → V} (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) (A : Set ι)
    {v : A → V → V} {p : V → V}
    (op : CircleSurgery X.pts Y.pts (fun j : A => u j.val) v p) :
    (∃ J' : Four, IsJ (s - Nat.card A) J' ∧ IsSum J'.pts N.pts Y.pts) ∧
    Spanned (fun j => v j '' belt) Y.pts ∧
    Basis.ProductPosition N (s - Nat.card A) Y (fun j : {j // j ∉ A} => p ∘ u j.val) := by
  have w := (withHandles_iff_sum r D g hn hx).mpr ⟨J,h,d⟩
  obtain ⟨z,k⟩ := basis_surgery H hn sc hx w hu b hb A op
  exact ⟨(withHandles_iff_sum r D g hn (H.closed op hx)).mp z,k⟩

/-- Proposition 3.1 with a literal J # Σ decomposition of the surgery
manifold. Transport from any diffeomorphic representative by IsSum.post. -/
theorem proposition_3_1_sum (r : SmoothReplacement) (P : RecognitionInputs)
    (D : LinkData ι) (hb : D.HasBasis) {U : ι → Region} (hu : Spanned U (sphere 4)) :
    (Isotopic true (sphere 4) ∅ D.L U ↔ IsJ (Nat.card ι) D.Y) ∧
    (∀ J N : Four, IsJ (Nat.card ι) J → HomotopyFourSphere N → IsSum J.pts N.pts D.Y.pts →
      Diffeomorphic N.pts (sphere 4) ∧ Isotopic true (sphere 4) ∅ D.L U) := by
  obtain ⟨q,k⟩ := proposition_3_1 P D hb hu
  let G := P.basis.gluing
  exact ⟨q,fun _ N h t d => k N t
    (WithHandles.of_sum r G.move G.attach G.puncture t.1 D.closed h d)⟩

end Brunnian
