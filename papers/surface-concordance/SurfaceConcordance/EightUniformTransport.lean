import SurfaceConcordance.EightUniformStep

/-! Induction through all actual attachments in one fixed history. -/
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
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {E : Type} [TopologicalSpace E] [ChartedSpace (Euc 4) E] [IsManifold (𝓡 4) ∞ E]
    {p : C(E,Z)} {R : Set S} {u v : C(S,E)}

theorem transport (H : History Z k P B φ W) (cov : IsCoveringMap p)
    (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2)
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    {a : Bool → S → Z} (left : ∀ x,p (u x) = a false x) (right : ∀ x,p (v x) = a true x)
    (iso : IsotopyOn R u v) :
    ∀ [hw : T2Space W] [sc : SecondCountableTopology W] [mw : IsManifold (𝓡 4) ∞ W]
      {c : C(W,Z)}, H.Retracts c →
      ∀ [ch : ChartedSpace (Euc 4) (Pull p c)] [ms : IsManifold (𝓡 4) ∞ (Pull p c)],
        IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c) →
        ∀ {g : Bool → S → W}, H.Admits (S:=fun _ : Bool => S) a g → Transported p c R u v g := by
  induction H with
  | refl =>
    intro hw sc mw c hc ch ms dq g ad
    change g = a at ad
    change c = ContinuousMap.id Z at hc
    subst c g
    obtain ⟨A,h₀,h₁,steady,sm,emb⟩ := iso
    let q := forget p (ContinuousMap.id Z)
    obtain ⟨tF,sF⟩ := topology_cover q (pull_cover p _ cov)
      (fun z => (fiber_count p _ z).trans (two _))
    let B := carry p (ContinuousMap.id Z) A (p.comp A) (fun _ => rfl)
    refine ⟨B,?_,?_,?_,trace_smooth q dq A B p (fun _ => rfl) (fun z => dp _) sm emb ?_⟩
    · intro x
      exact Prod.ext (h₀ x) ((congrArg p (h₀ x)).trans (left x))
    · intro x
      exact Prod.ext (h₁ x) ((congrArg p (h₁ x)).trans (right x))
    · intro x hx t
      exact Subtype.ext (congrArg (fun e => (e,p e)) ((steady x hx t).trans (h₀ x).symm))
    · intro t x y e
      exact (emb t).isEmbedding.injective (congrArg (fun z => z.val.1) e)
  | @attach k P tp B φ X Y tx ty cx cy mx hx sc con o prev b pos D disk G j agrees smooth ih =>
    intro hw scy my c hc ch ms dq g ad
    obtain ⟨q,r,hq,hr,rfl⟩ := hc
    obtain ⟨s,es,h,ds,next⟩ := ad
    obtain ⟨tF,sF⟩ := topology_cover _ (pull_cover p (q.comp r) cov)
      (fun y => (fiber_count p _ y).trans (two _))
    obtain ⟨chX,mX,dX⟩ := smooth_cover _ (pull_cover p q cov).isLocalHomeomorph
    letI := chX
    letI := mX
    exact transport_step cov o s es b pos ds disk G j agrees smooth g next q hr dX dq
      (ih hq dX h)

theorem Transported.endpoints {c : C(W,Z)} [ChartedSpace (Euc 4) (Pull p c)]
    {g : Bool → S → W} (lift : Transported p c R u v g) :
    ∃ U V : C(S,Pull p c),
      (∀ x,(U x).val = (u x,g false x)) ∧ (∀ x,(V x).val = (v x,g true x)) ∧
      ((forget p c : Pull p c → W) ∘ U = g false) ∧
      ((forget p c : Pull p c → W) ∘ V = g true) ∧
      IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ U ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ V ∧
      IsotopyOn R U V := by
  obtain ⟨A,h₀,h₁,steady,sm,emb⟩ := lift
  exact ⟨⟨_,A.continuous.comp (continuous_id.prodMk (continuous_const (y:=(0:I))))⟩,
    ⟨_,A.continuous.comp (continuous_id.prodMk (continuous_const (y:=(1:I))))⟩,
    h₀,h₁,funext (fun x => congrArg Prod.snd (h₀ x)),funext (fun x => congrArg Prod.snd (h₁ x)),
    emb 0,emb 1,A,fun _ => rfl,fun _ => rfl,steady,sm,emb⟩

end SurfaceConcordance.Sum.Glue.Six.History
