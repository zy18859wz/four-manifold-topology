import SurfaceConcordance.EquivariantLoop
import SurfaceConcordance.ChartConnectivity

/-! Charted-space existence version. The ambient model can have boundary.
No action or covering is assumed to have been chosen in advance. -/
noncomputable section
namespace SurfaceConcordance.Equivariant
open Topology Sum Cell Geometric
open scoped Manifold
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S}
    {f : C(S,X)} (γ : Path f f)
    [ChartedSpace (Euc 2) S] [ConnectedSpace S] [LocallyCompactSpace S]
    {U : Type*} [TopologicalSpace U] [ChartedSpace U X] [ConnectedSpace X]
    (J : ModelWithCorners ℝ (Euc 4) U)

include J in
theorem universal_lift (nul : (trace γ v).Homotopic (Path.refl (f v))) :
    ∃ (T : SubgroupCover v ⊥) (C : SubgroupCover (f v) ⊥) (t : Deck T) (d : Deck C)
      (F : C(T.Total,C.Total)) (L : F.Homotopy F),
      F T.point = C.point ∧ (∀ z, C.projection (F z) = f (T.projection z)) ∧
      (∀ g z, F (t.move g z) = d.move (FundamentalGroup.map f v g) (F z)) ∧
      (∀ s z, C.projection (L (s,z)) = γ s (T.projection z)) ∧
      ∀ g s z, L (s,t.move g z) = d.move (FundamentalGroup.map f v g) (L (s,z)) := by
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  letI := chart_locallyPathConnected (M:=X) J
  letI := chart_pathConnected (M:=X) J
  obtain ⟨T⟩ := chart_subgroupCover (𝓡 2) v ⊥
  obtain ⟨C⟩ := chart_subgroupCover J (f v) ⊥
  obtain ⟨t⟩ := External.universal_deck T
  obtain ⟨d⟩ := External.universal_deck C
  exact ⟨T,C,t,d,lift_loop γ t d nul⟩

end SurfaceConcordance.Equivariant
