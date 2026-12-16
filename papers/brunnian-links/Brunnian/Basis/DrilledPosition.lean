module

public import Brunnian.Basis.PunctureUnit
public import Brunnian.Surgery.Drill

/-! # The compact exterior of a full product-position system -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

/-- The interior connected sum of m copies of S¹ × D³. When m is zero
the ambient sphere is left unchanged. The one-term case is literal. -/
def SolidSum : ℕ → Region → Prop
  | 0, X => Diffeomorphic (sphere 4) X
  | 1, X => Diffeomorphic handle X
  | m + 2, X => ∃ Y : Four, Y.Compact ∧ SolidSum (m+1) Y.pts ∧ IsSum handle Y.pts X

theorem SolidSum.post {X Y : Region} {m : ℕ} (s : SolidSum m X) (d : Diffeomorphic X Y) :
    SolidSum m Y := by
  match m with
  | 0 | 1 => exact Diffeomorphic.trans s d
  | m + 2 =>
    obtain ⟨Z,c,h,⟨p⟩⟩ := s
    obtain ⟨f,hf⟩ := d
    exact ⟨Z,c,h,⟨p.post hf⟩⟩

namespace Basis

variable {ι : Type} [Finite ι] {N X : Four} {s : ℕ} {u : ι → V → V} {i : ι}

theorem Position.last_drill (T : Position N X 0 u i) (h : IsEmpty {j // j ≠ i})
    (p : SpherePuncture) (a : CollarExtension) (hn : N.pts = sphere 4)
    (cx : X.Closed) (t : Tubes handle X.pts u) :
    Diffeomorphic handle (drill handle X.pts u) := by
  have e : Diffeomorphic (T.rest univ) (sphere 4) := by
    have r : Diffeomorphic N.pts T.S.Z.pts := T.S.rest
    rw [T.rest_all,drill_empty,← hn]
    exact r.symm
  obtain ⟨m,k,_⟩ := t.exterior X.manifold standard_shapes.handleMan standard_shapes.handleCpt
  refine Diffeomorphic.trans ⟨_,T.S.P.exterior⟩
    (T.drilledDiagram.eliminate_right p a
      (T.S.P.exterior.manifoldDim standard_shapes.handleMan) m e ?_)
  rw [k]
  intro y hy
  refine ⟨(closed_int cx).ge (T.S.D.inr.maps (T.domain_sub univ hy)),?_⟩
  intro z
  obtain ⟨j,hj⟩ := mem_iUnion.mp z
  by_cases b : j = i
  · subst j
    exact disjoint_left.mp (T.right_clear univ) ⟨y,hy,rfl⟩ hj
  exact h.false ⟨j,b⟩

theorem solid_sum (p : SpherePuncture) (a : CollarExtension) (hn : N.pts = sphere 4)
    (cx : X.Closed) (t : Tubes handle X.pts u) (z : ProductPosition N s X u) :
    SolidSum s (drill handle X.pts u) := by
  induction s generalizing ι X with
  | zero =>
    obtain ⟨e,d⟩ := z
    rw [drill_empty,SolidSum,← hn]
    exact d
  | succ s ih =>
    obtain ⟨i,T,g⟩ := z
    cases s with
    | zero => exact T.last_drill g.1 p a hn cx t
    | succ s =>
      have h := ih T.S.closed T.S.W.tubes g
      have k := T.S.W.tubes
      have m := (k.exterior T.S.Z.manifold standard_shapes.handleMan standard_shapes.handleCpt).1
      have j := k.connected_exterior T.S.Z.manifold T.S.Z.isConnected standard_shapes.handleMan
        standard_shapes.handleCpt (by rw [standard_shapes.handleFace]; exact connected_seam)
      obtain ⟨Y,hY⟩ := body_of_connected m j
      exact ⟨Y,by rw [Body.Compact,hY]; exact k.compact_exterior T.S.Z.manifold T.S.closed.1,
        hY.symm ▸ h,by rw [hY]; exact T.drilled_sum⟩

end Basis
end Brunnian
