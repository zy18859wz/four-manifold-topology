import SurfaceConcordance.NineIndexSurface

/-! The unnumbered conclusion following Proposition 8.1, for the very
surfaces obtained by disk-bundle construction and dual stabilization. -/
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [ConnectedSpace W] [CompactSpace W]

/-- Both conclusions hold in the full group of every subsequent sum,
at the respective retained basepoint of either endpoint. -/
def AllIndices (F G : C(S,W)) (v : S) : Prop :=
  ∀ (k : ℕ) (P : Fin k → Type) [∀ i, TopologicalSpace (P i)] [∀ i,T2Space (P i)]
    [∀ i,ConnectedSpace (P i)] [∀ i,ChartedSpace (Euc 4) (P i)]
    [∀ i,IsManifold (𝓡 4) ∞ (P i)] [∀ i,SecondCountableTopology (P i)]
    (p : ∀ i,P i) (B : ∀ i,Disks 4 Unit (P i)) (ψ : Fin k → Rim ≃ₜ Rim),
    (∀ i,DiskSmooth (𝓡 4) ((B i).e ())) →
    ∀ (W' : Type) [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] (u w : C(S,W')),
    Sequence (S:=fun _ : Bool => S) (fun r => ⇑(if r then G else F)) k P B ψ W'
      (fun r => ⇑(if r then w else u)) →
      ∀ r : Bool, IndexConclusions (FundamentalGroup.map (if r then w else u) v).range P p

local notation "W₀" => space (𝓡∂ 4) W
local notation "ιW" => SmoothInterior.inclusion (𝓡∂ 4) W
local instance : ChartedSpace (Euc 4) W₀ := euclidean (𝓡∂ 4) W
local instance : IsManifold (𝓡 4) ∞ W₀ := manifold (𝓡∂ 4) W

def IndexedEndpoints {Y : Type} [TopologicalSpace Y] (π : C(S,Y))
    (χ : ∀ p,FundamentalGroup Y (π p) →* Bit) (a : Round) : Prop :=
  ∃ (F G : C(S,W₀)) (v : S) (d : C(Round,W₀)) (s : S),
    InteriorEmbedding (𝓡∂ 4) F ∧ InteriorEmbedding (𝓡∂ 4) G ∧
    Images ((ιW).comp F) ((ιW).comp G) v π (χ v) ∧
    InteriorEmbedding (𝓡∂ 4) d ∧ Framed d ∧ DualPoint F d s a ∧ DualPoint G d s a ∧
    ExteriorIso (W:=W) F ∧ ExteriorIso (W:=W) G ∧ Survives F G ∧
    AllIndices ((ιW).comp F) ((ιW).comp G) v

theorem Pair.indexed {Y : Type} [TopologicalSpace Y] {π : C(S,Y)} {χ : ∀ p,FundamentalGroup Y (π p) →* Bit}
    {a : Round} (h : Pair (W:=W) π χ a) {n : ℕ} (hn : 1 ≤ n) (gen : ∀ v : S, HasSurfaceGenus v n) :
    IndexedEndpoints (W:=W) π χ a := by
  obtain ⟨F,G,v,d,s,T,ef,eg,im,ed,fr,fd,gd,fe,ge,_,_,_,_,_,_,per⟩ := h
  refine ⟨F,G,v,d,s,ef,eg,im,ed,fr,fd,gd,fe,ge,per,?_⟩
  intro k P tp hp cp ch sm sc p B ψ disk W' tw cw u w seq r
  exact index_after_sums im hn (gen v) p disk u w seq r

variable (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (Euc 2) B] [IsManifold (𝓡 2) ∞ B]

/-- Actual compact example, with the same endpoints witnessing the dual,
exterior and nonconcordance assertions and the final index observation. -/
theorem proposition_8_1_final (g : ℕ) (hg : 1 ≤ g) (gen : NonorientableGenus B (g+1)) (a c : Round) :
    ∃ E : Type, ∃ t : TopologicalSpace E, letI := t
    ∃ lp : LocallyPathConnectedSpace E, letI := lp
    ∃ haus : T2Space E, letI := haus
    ∃ comp : CompactSpace E, letI := comp
    ∃ pc : PathConnectedSpace E, letI := pc
    ∃ sc : SecondCountableTopology E, letI := sc
    ∃ ch : ChartedSpace (Euc 2) E, letI := ch
    ∃ sm : IsManifold (𝓡 2) ∞ E, letI := sm
    ∃ (o : OrientedAtlas 2 E) (π : C(E,B)) (D : Double π),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ D.Reverses o ∧ (∀ e,HasSurfaceGenus (S:=E) e g) ∧
      ∃ (_ : CompactSpace D.Total) (_ : ConnectedSpace D.Total)
        (_ : SecondCountableTopology D.Total) (_ : ChartedSpace (EuclideanHalfSpace 4) D.Total)
        (_ : IsManifold (𝓡∂ 4) ∞ D.Total),
        ∃ (L : Disks 4 Unit (space (𝓡∂ 4) D.Total)) (T : Disks 4 Unit PairSpace),
          (∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ c) ∧
          ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
            (_ : T2Space W) (_ : SecondCountableTopology W) (_ : CompactSpace W) (_ : ConnectedSpace W)
            (_ : IsManifold (𝓡∂ 4) ∞ W),
            Attached (Z:=D.Total) W L T ∧ IndexedEndpoints (W:=W) π D.character a := by
  obtain ⟨E,t,lp,haus,comp,pc,sc,ch,sm,o,π,D,loc,rev,rank,_,cz,co,sz,chart,man,_,_,st⟩ :=
    proposition_8_1 B g hg gen a c
  letI := t
  letI := lp
  letI := haus
  letI := comp
  letI := pc
  letI := sc
  letI := ch
  letI := sm
  letI := cz
  letI := co
  letI := sz
  letI := chart
  letI := man
  obtain ⟨_,_,L,T,_,_,avoid,W,tw,cw,hw,sw,compact,con,mw,att,pair⟩ := st
  letI := tw
  letI := cw
  letI := hw
  letI := sw
  letI := compact
  letI := con
  letI := mw
  exact ⟨E,t,lp,haus,comp,pc,sc,ch,sm,o,π,D,loc,rev,rank,cz,co,sz,chart,man,L,T,avoid,
    W,tw,cw,hw,sw,compact,con,mw,att,pair.indexed hg rank⟩

end SurfaceConcordance.CompactExample
