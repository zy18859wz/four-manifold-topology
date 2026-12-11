import SurfaceConcordance.EightUniformTransport

/-! The extension is chosen before any surface, genus, fixed set, pair
of maps, or isotopy. Only admissibility is tested on a particular pair. -/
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
variable {E : Type} [TopologicalSpace E] [ChartedSpace (Euc 4) E]

/-- All pairs in the old cover, with arbitrary relative locus, are
transported in this single cover with its fixed smooth structure. -/
def UniformOn (H : History Z k P B φ W) (p : C(E,Z)) (c : C(W,Z))
    [ChartedSpace (Euc 4) (Pull p c)] : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    (R : Set S) (u v : C(S,E)) (a : Bool → S → Z) (g : Bool → S → W),
    (∀ x,p (u x) = a false x) → (∀ x,p (v x) = a true x) →
    IsotopyOn R u v → H.Admits (S:=fun _ : Bool => S) a g →
    Transported p c R u v g

/-- Both the actual projection and the atlas are independent of all
subsequent surface data. -/
def UniformExtension (H : History Z k P B φ W) (p : C(E,Z)) : Prop :=
  ∃ c : C(W,Z), H.Retracts c ∧
    IsCoveringMap (forget p c) ∧ (∀ y,Nat.card ((forget p c) ⁻¹' {y}) = 2) ∧
    PathConnectedSpace (Pull p c) ∧ T2Space (Pull p c) ∧ SecondCountableTopology (Pull p c) ∧
    ∃ ch : ChartedSpace (Euc 4) (Pull p c), letI := ch
      IsManifold (𝓡 4) ∞ (Pull p c) ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c) ∧
      H.UniformOn p c

def AllHistories (p : C(E,Z)) : Prop :=
  ∀ (k : ℕ) (P : Fin k → Type) [∀ i,TopologicalSpace (P i)] [∀ i,T2Space (P i)]
    [∀ i,ChartedSpace (Euc 4) (P i)] [∀ i,SecondCountableTopology (P i)]
    (B : ∀ i,Disks 4 Unit (P i)) (φ : Fin k → Rim ≃ₜ Rim)
    (W : Type) [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [ConnectedSpace W] [T2Space W] [SecondCountableTopology W] [IsManifold (𝓡 4) ∞ W]
    (H : History Z k P B φ W), H.UniformExtension p

variable [IsManifold (𝓡 4) ∞ E] [T2Space E] [ConnectedSpace E] {p : C(E,Z)}

theorem uniform_extension (H : History Z k P B φ W)
    [ht : ∀ i,T2Space (P i)] [ct : ∀ i,ChartedSpace (Euc 4) (P i)]
    [st : ∀ i,SecondCountableTopology (P i)]
    [ConnectedSpace W] [T2Space W] [SecondCountableTopology W] [IsManifold (𝓡 4) ∞ W]
    (cov : IsCoveringMap p) (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2)
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p) :
    H.UniformExtension p := by
  obtain ⟨c,pin⟩ := H.retracts_exists
  obtain ⟨cq,n,pc,haus,count,ch,m,dq⟩ := H.smooth_pull cov two pin
  letI := ch
  letI := m
  refine ⟨c,pin,cq,n,pc,haus,count,ch,m,dq,?_⟩
  intro S ts hs ss cs chs ms R u v a g left right iso ad
  exact H.transport cov two dp left right iso pin dq ad

theorem all_histories (cov : IsCoveringMap p) (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2)
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p) : AllHistories p := by
  intro k P tp ht ct st B φ W tw cw co hw sw mw H
  exact H.uniform_extension cov two dp

end SurfaceConcordance.Sum.Glue.Six.History
