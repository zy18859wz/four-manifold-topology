module

public import Brunnian.Partner.HalfNeighborhood

/-! # The intrinsic interior of a connected manifold is connected -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Partner

theorem ManifoldDim.connected_inside {n : ℕ} {A : Region} (m : ManifoldDim n A)
    (c : IsConnected A) : IsConnected (inside n A) := by
  obtain ⟨x,hx⟩ := c.nonempty
  obtain ⟨w,hw,_⟩ := interior_near m isOpen_univ (x := x) ⟨hx,mem_univ _⟩
  refine ⟨⟨w,hw⟩,?_⟩
  rintro U W hu hw cov ⟨u,ui,uU⟩ ⟨v,vi,vW⟩
  let I := inside n A
  let lift (B : Region) := interior (B ∪ Iᶜ)
  have loc {O B : Region} (ho : IsOpen O) (s : I ∩ O ⊆ B) : O ⊆ lift B := by
    apply interior_maximal _ ho
    intro z hz
    exact or_iff_not_imp_right.mpr fun h => s ⟨by_contra h,hz⟩
  by_contra hn
  have total : A ⊆ lift U ∪ lift W := by
    intro z hz
    obtain ⟨O,ho,hzO,_,hp⟩ := connected_near m isOpen_univ (x := z) ⟨hz,mem_univ _⟩
    by_cases h : (I ∩ O ∩ U).Nonempty
    · left
      refine loc ho (fun y hy => ?_) hzO
      refine (cov hy.1).resolve_right (fun he => ?_)
      obtain ⟨r,hr,t⟩ := hp U W hu hw (inter_subset_left.trans cov) h ⟨_,hy,he⟩
      exact hn ⟨r,hr.1,t⟩
    · right
      exact loc ho (fun y hy => (cov hy.1).resolve_left (fun he => h ⟨y,hy,he⟩)) hzO
  obtain ⟨y,hy,hy'⟩ := c.isPreconnected _ _ isOpen_interior isOpen_interior total
    ⟨u,inside_subset ui,loc hu inter_subset_right uU⟩
    ⟨v,inside_subset vi,loc hw inter_subset_right vW⟩
  obtain ⟨z,hz,h₁,h₂⟩ := interior_near m (isOpen_interior.inter isOpen_interior)
    (x := y) ⟨hy,hy'⟩
  exact hn ⟨z,hz,(interior_subset h₁).resolve_right (fun h => h hz),
    (interior_subset h₂).resolve_right (fun h => h hz)⟩

theorem Body.connected_inside {n : ℕ} (X : Body n) : IsConnected (inside n X.pts) :=
  X.manifold.connected_inside X.isConnected

end Brunnian
