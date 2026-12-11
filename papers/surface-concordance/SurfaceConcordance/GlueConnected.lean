import SurfaceConcordance.GlueClosed

/-! Connectedness before and after removing balls. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {ι A S X : Type*} {B : ι → Type*} [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] [TopologicalSpace X]
    {a : ι → S → A} {b : ∀ i, S → B i}

theorem connected_criterion [Nonempty X] (f : ∀ L : C(X,ℕ), ∀ x y, L x = L y) :
    ConnectedSpace X := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance,?_⟩
  intro U hU
  let L : C(X,ℕ) := ⟨fun x => if x ∈ U then 1 else 0,
    continuous_if (by intro x hx; exact (show x ∈ (∅ : Set X) from
      (isClopen_iff_frontier_eq_empty.mp hU) ▸ (show x ∈ frontier U from hx)).elim)
      continuousOn_const continuousOn_const⟩
  rcases U.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact .inl e
  right
  apply eq_univ_iff_forall.mpr
  intro y
  by_contra hy
  have h := f L x y
  simp [L,hx,hy] at h

theorem same [PreconnectedSpace X] (L : C(X,ℕ)) (x y) : L x = L y :=
  isPreconnected_univ.constant L.continuous.continuousOn (mem_univ x) (mem_univ y)

namespace Joined
variable (F : Joined a b X) [Nonempty S]

include F in
theorem connected_base [ConnectedSpace X] [Finite ι] [TopologicalSpace S]
    [PreconnectedSpace S] (ha : ∀ i, Continuous (a i)) : ConnectedSpace A := by
  let z : S := Classical.arbitrary S
  have hne : Nonempty A := by
    rcases F.covers (Classical.arbitrary X) with ⟨x,-⟩|⟨i,-,-⟩
    · exact ⟨x⟩
    exact ⟨a i z⟩
  apply connected_criterion
  intro L x y
  obtain ⟨K,h,-⟩ := F.lift L (fun i => ContinuousMap.const _ (L (a i z)))
    (fun i t => same (L.comp ⟨a i,ha i⟩) t z)
  exact (h x).symm.trans ((same K _ _).trans (h y))

include F in
theorem connected [ConnectedSpace A] [∀ i, PreconnectedSpace (B i)] : ConnectedSpace X := by
  let z : S := Classical.arbitrary S
  have hne : Nonempty X := ⟨F.base (Classical.arbitrary A)⟩
  apply connected_criterion
  intro L x y
  have h (p : X) : ∃ v, L p = L (F.base v) := by
    rcases F.covers p with ⟨u,rfl⟩|⟨i,u,rfl⟩
    · exact ⟨u,rfl⟩
    refine ⟨a i z,?_⟩
    rw [F.meet]
    exact same (L.comp ⟨F.limb i,(F.right i).continuous⟩) u (b i z)
  obtain ⟨u,hu⟩ := h x
  obtain ⟨v,hv⟩ := h y
  exact hu.trans ((same (L.comp ⟨F.base,F.left.continuous⟩) u v).trans hv.symm)
end Joined
end SurfaceConcordance.Sum.Glue
