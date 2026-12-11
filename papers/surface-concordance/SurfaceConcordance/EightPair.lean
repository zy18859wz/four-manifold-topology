import SurfaceConcordance.EightExterior
import SurfaceConcordance.EightImages
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (Euc 4) Z] [IsManifold (𝓡 4) ∞ Z] [ConnectedSpace Z]
set_option Elab.async false
set_option autoImplicit false

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [ConnectedSpace W] [CompactSpace W]
local notation "W₀" => space (𝓡∂ 4) W
local notation "ιW" => SmoothInterior.inclusion (𝓡∂ 4) W
local instance pairchartsW : ChartedSpace (Euc 4) W₀ := euclidean (𝓡∂ 4) W
local instance pairsmoothW : IsManifold (𝓡 4) ∞ W₀ := manifold (𝓡∂ 4) W
local instance pairconnW : ConnectedSpace W₀ := interiorConnected (𝓡∂ 4)

variable {Y : Type} [TopologicalSpace Y]
open CircleCount GraphBuild.Separation
/-- The two embedded images and their relative regular homotopy in the
open interior. Group and exterior assertions use the compact ambient. -/
def Pair (π : C(S,Y)) (χ : ∀ p,FundamentalGroup Y (π p) →* Bit) (a : Round) : Prop :=
  ∃ (F G : C(S,W₀)) (p : S) (d : C(Round,W₀)) (s : S) (M : Track F G),
    InteriorEmbedding (𝓡∂ 4) F ∧ InteriorEmbedding (𝓡∂ 4) G ∧
    Images ((ιW).comp F) ((ιW).comp G) p π (χ p) ∧
    InteriorEmbedding (𝓡∂ 4) d ∧ Framed d ∧ DualPoint F d s a ∧ DualPoint G d s a ∧
    ExteriorIso (W:=W) F ∧ ExteriorIso (W:=W) G ∧
    Generic M ∧ (∀ z,(M.map z).2 = z.2) ∧
    (∀ t,IsImmersion (𝓡 2) (𝓡 4) ∞ (fun x => ((M.map (x,t)).1 : W₀))) ∧
    (∃ U : Set W₀,IsOpen U ∧ range d ⊆ U ∧
      ∀ x t,F x ∈ U ∨ (M.map (x,t)).1 ∈ U → M.map (x,t) = (F x,t)) ∧
    (∃ u : UnitAddCircle ≃ₜ OrderedDouble M.map, ∀ θ,u (θ+half) = (u θ).swap) ∧
    totalCrossings M = 1 ∧ Survives F G

theorem stationary_near {X : Type} [TopologicalSpace X] [T2Space X]
    {F : C(S,X)} (Q : Patch F) (c : Continuous Q.move)
    {d : C(Round,X)} (miss : Disjoint (range d) (range Q.P)) :
    ∃ U : Set X, IsOpen U ∧ range d ⊆ U ∧
      ∀ x t,F x ∈ U ∨ Q.move (x,t) ∈ U → Q.move (x,t) = F x := by
  let A := Q.active ×ˢ (univ : Set I)
  have compact := (Q.active_compact.prod (isCompact_univ (X:=I))).image c
  refine ⟨(Q.move '' A)ᶜ,compact.isClosed.isOpen_compl,?_,?_⟩
  · rintro _ h ⟨⟨x,t⟩,⟨⟨z,hz,rfl⟩,_⟩,rfl⟩
    exact disjoint_left.mp miss h ⟨_,(Q.on_patch z t).symm⟩
  · intro x t hx
    apply Q.stationary
    intro m
    exact hx.elim (fun k => k ⟨(x,0),⟨m,mem_univ _⟩,Q.at_zero x⟩)
      (fun k => k ⟨(x,t),⟨m,mem_univ _⟩,rfl⟩)

variable {f : C(S,Z)} {B : Patch f} {v : S} {U : Set Z}
    {M : Type} [TopologicalSpace M] {e : C(M × ℝ,Z)} {b : Cylinder → M}
    {t : FundamentalGroup Z (f v)}
    {D : Disks 4 Unit Z} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {a c : Round}

theorem pair_of_step
    (asp : HasContractibleCover Z) (os : OrientedAtlas 2 S)
    {n : ℕ} (hn : 1 ≤ n) (gen : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom f v (Path.refl _)))
    (ad : Adapted B e b U) (core : IsCore e b (ContinuousMap.id Z) f v (Path.refl _) t)
    (nt : t ∉ baseGroup f v)
    (π : C(S,Y)) (χ : ∀ p,FundamentalGroup Y (π p) →* Bit)
    (p : S) (ρ : FundamentalGroup Z (f p) →* FundamentalGroup Y (π p))
    (bij : Function.Bijective ρ) (inj : Function.Injective (FundamentalGroup.map f p))
    (proj : ρ.comp (FundamentalGroup.map f p) = FundamentalGroup.map π p)
    (ker : (FundamentalGroup.map f p).range.map ρ = (χ p).ker)
    (idx : (FundamentalGroup.map f p).range.index = 2)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    {A L : Set Z} (ca : IsCompact A) (ins : range B.P ⊆ A)
    (hp : f p ∉ A) (hv : f v ∈ A)
    (op : IsOpen L) (lc : IsConnected L) (mem : f p ∈ L) (la : Disjoint L A)
    (G : Step W₀ D T ψ) (eD : Extension D) (eT : Extension T)
    {extL : Z → space (𝓡∂ 4) W} {extR : PairSpace → space (𝓡∂ 4) W}
    (l : ExteriorMap D G.base extL) (r : ExteriorMap T (G.limb ()) extR)
    (left : range (D.e ()) ⊆ L) (off : range f ∪ A ⊆ (range (D.e ()))ᶜ)
    (avoid : ∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ c) :
    Pair (W:=W) π χ a := by
  obtain ⟨F,eF,d,s,Q,sq,O,ed,frame,dual,miss,carry,acc,vs,away,φ,u,_,eq,eq'⟩ :=
    surgery (B:=B) ef ad.smooth p v ca ins hp hv op lc mem la G eD eT l r left off avoid
  let g := finish Q sq eF
  have eg := finish_emb Q sq eF
  have dual' := finish_dual Q sq eF miss dual
  have cf := (Q.smooth sq eF.contMDiff).continuous
  let track : Track F g := Q.track cf
  obtain ⟨H,oh,dh,fixed⟩ := stationary_near Q cf miss
  refine ⟨F,g,p,d,s,track,eF,eg,
    images p f F g π (χ p) ρ bij inj proj ker idx φ eq u eq' (ιW)
      (interiorEquivalence (W:=W) (𝓡∂ 4)),ed,frame,dual,dual',
    full_exterior (W:=W) eF ed dual,full_exterior (W:=W) eg ed dual',Q.generic sq eF,
    fun _ => rfl,Q.immersion sq eF,⟨H,oh,dh,fun x r h => Prod.ext (fixed x r h) rfl⟩,
    ⟨Q.ordered cf eF.isEmbedding.injective,Q.swap cf eF.isEmbedding.injective⟩,
    Q.total cf eF.isEmbedding.injective,?_⟩
  exact persists asp os hn gen pi ad core nt eF ed dual sq miss
    (fun z hz => (l _ (off hz)).2.contMDiffAt.continuousAt) subset_union_left
    (ins.trans subset_union_right) carry acc vs away G eD eT l off
    ((isCompact_range f.continuous).union ca)

end SurfaceConcordance.CompactExample
