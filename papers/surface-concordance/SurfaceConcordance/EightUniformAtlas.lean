import SurfaceConcordance.EightUniformHistory

/-! The same connected smooth double cover works for every admissible
collection of surfaces. Its underlying space is a concrete fiber product. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
variable {E : Type} [TopologicalSpace E] {p : C(E,Z)}
    (cov : IsCoveringMap p) (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2)

include cov two in
theorem connected_pull [ConnectedSpace E] [T2Space E] (H : History Z k P B φ W)
    [conn : ConnectedSpace W] {c : C(W,Z)} (pin : H.Retracts c) :
    ConnectedSpace (Pull p c) := by
  revert conn
  induction H with
  | refl =>
    intro _
    change c = ContinuousMap.id Z at pin
    subst c
    exact id_connected p
  | @attach k P tp B φ X Y tx ty cx cy mx hx sc con o prev b pos D disk G j agrees smooth ih =>
    intro conn
    obtain ⟨q,r,hq,hr,rfl⟩ := pin
    letI := ih hq
    letI := chart_pathConnected (M:=Y) (𝓡 4)
    exact pull_connected_step cov two q G (closed_old pos D disk) hr

include cov two in
theorem smooth_pull [ConnectedSpace E] [T2Space E] (H : History Z k P B φ W)
    [ConnectedSpace W] [T2Space W] [SecondCountableTopology W] [IsManifold (𝓡 4) ∞ W]
    {c : C(W,Z)} (pin : H.Retracts c) :
    IsCoveringMap (forget p c) ∧ (∀ y,Nat.card ((forget p c) ⁻¹' {y}) = 2) ∧
    PathConnectedSpace (Pull p c) ∧ T2Space (Pull p c) ∧ SecondCountableTopology (Pull p c) ∧
    ∃ ch : ChartedSpace (Euc 4) (Pull p c), letI := ch
      IsManifold (𝓡 4) ∞ (Pull p c) ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c) := by
  have hc := pull_cover p c cov
  have n (y) := (fiber_count p c y).trans (two _)
  obtain ⟨t,s⟩ := topology_cover (forget p c) hc n
  obtain ⟨ch,m,d⟩ := smooth_cover (forget p c) hc.isLocalHomeomorph
  letI := ch
  letI := H.connected_pull cov two pin
  exact ⟨hc,n,chart_pathConnected (M:=Pull p c) (𝓡 4),t,s,ch,m,d⟩

/-- Transport an already chosen lift through an actual history. This formula
has no dependence on a partner surface, on a moving ball or on an isotopy. -/
def carry {S : Type} [TopologicalSpace S] (p : C(E,Z)) (c : C(W,Z))
    (u : C(S,E)) (g : C(S,W)) (h : ∀ x,p (u x) = c (g x)) : C(S,Pull p c) :=
  ⟨fun x => ⟨(u x,g x),h x⟩,(u.continuous.prodMk g.continuous).subtype_mk _⟩

theorem carry_projects {S : Type} [TopologicalSpace S] (c : C(W,Z))
    (u : C(S,E)) (g : C(S,W)) (h : ∀ x,p (u x) = c (g x)) :
    (forget p c : Pull p c → W) ∘ carry p c u g h = g := rfl

end SurfaceConcordance.Sum.Glue.Six.History
