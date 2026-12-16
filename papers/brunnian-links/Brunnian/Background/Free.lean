module

public import Brunnian.Background.Products
public import Brunnian.Basis.FreeSum

/-!
# Fundamental groups of the standard targets

Only van Kampen for a connected sum and the standard factor groups enter
here. In particular no smooth realization of automorphisms is required.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

theorem free_handles (s : Basis.SumGroups) (h₃ : SimplyConnectedSpace ↥(sphere 3))
    {N X : Four} (hn : Subsingleton N.π) (hc : X.Closed) {m : ℕ}
    (h : WithHandles m N.pts X.pts) :
    Nonempty (FreeGroup (Fin m) ≃* X.π) := by
  induction m generalizing X with
  | zero =>
    obtain ⟨b⟩ := Basis.trivial_basis (ι := Fin 0) hn
    obtain ⟨i,_,bi⟩ := Emb.of_diffeomorphic N X h
    exact ⟨b.trans (i.equiv bi)⟩
  | succ m ih =>
    obtain ⟨Y,hY,hw,⟨D⟩⟩ := h
    obtain ⟨b⟩ := ih hY hw
    obtain ⟨P⟩ := standard_product_model h₃
    obtain ⟨_,_,l,r,_,_,_,_,_,_,bl,br,_,_,v⟩ := s P.P Y X P.closed hY hc P.pts rfl D
    let i : Fin (m+1) := 0
    have he : Nat.card {j // j ≠ i} = m :=
      Nat.succ.inj ((Basis.card_rest i).trans (Nat.card_fin _))
    let e := FreeGroup.freeGroupCongr (Finite.equivFinOfCardEq he)
    obtain ⟨a,_⟩ := Basis.free_sum v i (P.e.trans (l.equiv bl).symm)
      (e.trans (b.trans (r.equiv br).symm))
    exact ⟨a⟩

theorem standard_free (s : Basis.SumGroups) (h₃ : SimplyConnectedSpace ↥(sphere 3))
    (h₄ : SimplyConnectedSpace ↥(sphere 4)) : StandardFree := by
  obtain ⟨N,hN,_,hn⟩ := standard_sphere h₄
  intro m X h
  exact free_handles s h₃ hn h.1 (by rw [hN]; exact h.2)

end Brunnian
