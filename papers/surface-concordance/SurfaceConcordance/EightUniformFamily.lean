import SurfaceConcordance.EightUniformChoice

/-! Arbitrary placements of the disks, arbitrary pairs from one fixed
family, and either prescribed lift of the common disk. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable [ConnectedSpace S]
variable {Z E : Type} [TopologicalSpace Z] [TopologicalSpace E]
    [ChartedSpace (Euc 4) Z] [ChartedSpace (Euc 4) E]
    {p : C(E,Z)} {R : Set S} {s : S} {a b : C(S,Z)}

/-- One can prescribe either point above the center of the disk. The two
compatible lifts are unique and agree throughout R, including along the
entire isotopy. -/
def EitherLift (p : C(E,Z)) (s : S) (R : Set S) (a b : C(S,Z)) : Prop :=
  ∀ e : E,p e = a s →
    ∃ U V : C(S,E), (p : E → Z) ∘ U = a ∧ (p : E → Z) ∘ V = b ∧ U s = e ∧ V s = e ∧
      IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ U ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ V ∧
      IsotopyOn R U V ∧
      (∀ U' : C(S,E), (p : E → Z) ∘ U' = a → U' s = e → U' = U) ∧
      (∀ V' : C(S,E), (p : E → Z) ∘ V' = b → V' s = e → V' = V)

theorem either_lift [IsManifold (𝓡 4) ∞ E] [IsManifold (𝓡 4) ∞ Z]
    [T2Space E] [SecondCountableTopology E] (cov : IsCoveringMap p)
    (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2) (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    {u v : C(S,E)} (pu : (p : E → Z) ∘ u = a) (pv : (p : E → Z) ∘ v = b)
    (iso : IsotopyOn R u v) (hs : s ∈ R) : EitherLift p s R a b := by
  intro e he
  obtain ⟨U,V,l,r,x,y,h,j,k⟩ := iso.either_sheet cov two dp hs (he.trans (congrFun pu s).symm)
  refine ⟨U,V,l.trans pu,r.trans pv,x,y,?_,?_,h,
    fun z h => j z (h.trans pu.symm),fun z h => k z (h.trans pv.symm)⟩
  · obtain ⟨A,h₀,_,_,_,emb⟩ := h
    rw [← show (fun z => A (z,0)) = (U : S → E) from funext h₀]
    exact emb 0
  · obtain ⟨A,_,h₁,_,_,emb⟩ := h
    rw [← show (fun z => A (z,1)) = (V : S → E) from funext h₁]
    exact emb 1

/-- The lifts U are fixed in the initial cover before any of the choices
of histories or indices. The endpoints of the transported isotopy are the
literal pairs (U L x, a x) and (U J x, b x) in the same pullback. -/
def AfterSums (p : C(E,Z)) (s : S) (R : Set S) (F : Finset ℕ+ → C(S,Z))
    (U : Finset ℕ+ → C(S,E)) : Prop :=
  ∀ (k : ℕ) (P : Fin k → Type) [∀ i,TopologicalSpace (P i)]
    (B : ∀ i,Disks 4 Unit (P i)) (φ : Fin k → Rim ≃ₜ Rim)
    (W : Type) [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [T2Space W] [SecondCountableTopology W] [IsManifold (𝓡 4) ∞ W]
    (H : History Z k P B φ W) (c : C(W,Z)), H.Retracts c →
    ∀ [ChartedSpace (Euc 4) (Pull p c)] [IsManifold (𝓡 4) ∞ (Pull p c)],
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c) →
      ∀ (L J : Finset ℕ+) (a b : C(S,W)),
        H.Admits (S:=fun _ : Bool => S) (fun i x => if i then F J x else F L x)
          (fun i x => if i then b x else a x) →
        Transported p c R (U L) (U J) (fun i x => if i then b x else a x) ∧
          EitherLift (forget p c) s R a b

/-- The same chosen lifts before and after arbitrary admissible histories. -/
def Coherent (p : C(E,Z)) (s : S) (R : Set S) (F : Finset ℕ+ → C(S,Z)) : Prop :=
  ∃ U : Finset ℕ+ → C(S,E), (∀ L,(p : E → Z) ∘ U L = F L) ∧
    (∀ L J, IsotopyOn R (U L) (U J)) ∧
    (∀ L J, EitherLift p s R (F L) (F J)) ∧ AfterSums p s R F U

theorem coherent [IsManifold (𝓡 4) ∞ E] [IsManifold (𝓡 4) ∞ Z]
    [T2Space E] [SecondCountableTopology E] (cov : IsCoveringMap p)
    (two : ∀ z,Nat.card (p ⁻¹' {z}) = 2) (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    (hs : s ∈ R) (F : Finset ℕ+ → C(S,Z)) (U : Finset ℕ+ → C(S,E))
    (pr : ∀ L,(p : E → Z) ∘ U L = F L) (iso : ∀ L J, IsotopyOn R (U L) (U J)) :
    Coherent p s R F := by
  refine ⟨U,pr,iso,fun L J => either_lift cov two dp (pr L) (pr J) (iso L J) hs,?_⟩
  intro k P tp B φ W tw cw hw scw mw H c pin ch ms dq L J a b ad
  have t := H.transport cov two dp
    (a:=fun i x => if i then F J x else F L x)
    (congrFun (pr L)) (congrFun (pr J)) (iso L J) pin dq ad
  obtain ⟨V,V',_,_,l,r,_,_,i⟩ := t.endpoints
  have cq := pull_cover p c cov
  have n (y) := (fiber_count p c y).trans (two _)
  obtain ⟨haus,sc⟩ := topology_cover _ cq n
  exact ⟨t,either_lift cq n dq (a:=a) (b:=b) l r i hs⟩

end SurfaceConcordance.Sum.Glue.Six.History
