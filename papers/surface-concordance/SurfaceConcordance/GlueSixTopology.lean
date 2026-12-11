import SurfaceConcordance.GlueSixDouble
import SurfaceConcordance.GlueSixAtlas

/-! Hausdorffness, second countability and smooth structure for the actual connected double cover. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem topology_cover {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    [T2Space W] [SecondCountableTopology W] (p : E → W) (hp : IsCoveringMap p)
    (two : ∀ x,Nat.card (p ⁻¹' {x}) = 2) :
    T2Space E ∧ SecondCountableTopology E := by
  letI disc (x : W) : DiscreteTopology (p ⁻¹' {x}) := (hp x).1
  letI fin (x : W) : Finite (p ⁻¹' {x}) := Nat.finite_of_card_ne_zero (by rw [two]; decide)
  choose U hu op pre e he using fun x : W => (hp x).2
  constructor
  · constructor
    intro x y ne
    by_cases eq : p x = p y
    · let V := p ⁻¹' U (p x)
      letI : T2Space V := (e (p x)).isEmbedding.t2Space
      let a : V := ⟨x,hu (p x)⟩
      let b : V := ⟨y,show p y ∈ U (p x) from by rw [eq]; exact hu (p y)⟩
      have hn : a ≠ b := fun h => ne (congrArg Subtype.val h)
      obtain ⟨A,B,oa,ob,ha,hb,h⟩ := t2_separation hn
      have om : IsOpenMap (Subtype.val : V → E) := (pre (p x)).isOpenEmbedding_subtypeVal.isOpenMap
      refine ⟨Subtype.val '' A,Subtype.val '' B,om _ oa,om _ ob,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨c,hc,rfl⟩ ⟨d,hd,e'⟩
      exact Set.disjoint_left.mp h hc (Subtype.val_injective e' ▸ hd)
    · obtain ⟨A,B,oa,ob,ha,hb,h⟩ := t2_separation eq
      exact ⟨_,_,oa.preimage hp.continuous,ob.preimage hp.continuous,ha,hb,h.preimage p⟩
  · obtain ⟨s,count,cov⟩ := TopologicalSpace.isOpen_iUnion_countable U op
    letI := count.to_subtype
    let V (i : s) := p ⁻¹' U i.val
    letI sc (i : s) : SecondCountableTopology (V i) :=
      (e i.val).isEmbedding.secondCountableTopology
    apply TopologicalSpace.secondCountableTopology_of_countable_cover (U:=V) (fun i => pre i.val)
    apply eq_univ_of_forall
    intro z
    have bel : p z ∈ ⋃ i ∈ s, U i := by rw [cov]; exact mem_iUnion.mpr ⟨p z,hu (p z)⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp bel
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hi'⟩


open Manifold
theorem smooth_double {W : Type*} [TopologicalSpace W] [T2Space W]
    [ConnectedSpace W] [SecondCountableTopology W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] {x : W} (χ : FundamentalGroup W x →* Bit)
    (onto : Function.Surjective χ) (D : SubgroupCover x χ.ker) :
    (∀ y : W,Nat.card ((D.projection : D.Total → W) ⁻¹' {y}) = 2) ∧
    T2Space D.Total ∧ SecondCountableTopology D.Total ∧
    ∃ ch : ChartedSpace (Euc 4) D.Total, letI := ch
    IsManifold (𝓡 4) ∞ D.Total ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ D.projection := by
  let _ := chart_pathConnected (M:=W) (𝓡 4)
  have two := two_fibers χ onto D
  obtain ⟨t,sc⟩ := topology_cover D.projection D.covering two
  exact ⟨two,t,sc,smooth_cover D.projection D.covering.isLocalHomeomorph⟩

end SurfaceConcordance.Sum.Glue.Six
