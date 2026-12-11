import SurfaceConcordance.EightSingle
import SurfaceConcordance.SevenOrientation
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
variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W] [ConnectedSpace W]
local notation "INC" => SmoothInterior.inclusion (𝓡 4) W
local instance chartsW : ChartedSpace (Euc 4) (space (𝓡 4) W) := euclidean (𝓡 4) W
local instance smoothW : IsManifold (𝓡 4) ∞ (space (𝓡 4) W) := manifold (𝓡 4) W
local instance connW : ConnectedSpace (space (𝓡 4) W) := interiorConnected (𝓡 4)
open GraphBuild.Separation

variable {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)]
    [∀ r,T2Space (R r)] {p : ∀ r,R r}
    {f : C(S,(space (𝓡 4) W))} {v : S} {z : Z} {Old : Subgroup (FundamentalGroup W (f v).val)}

set_option Elab.async false
set_option autoImplicit false
theorem single_exclusion (M : Sum.Decomposition W (f v).val Z z R p Old)
    (asp : HasContractibleCover Z) (os : OrientedAtlas 2 S) (o : InteriorOrientation (𝓡 4) W)
    {n : ℕ} (hn : 1 ≤ n) (gen : HasSurfaceGenus v n)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (f : S → (space (𝓡 4) W)))
    (pin : Function.Injective (surfaceHom ((INC).comp f) v (Path.refl _)))
    (sub : baseGroup ((INC).comp f) v ≤ Old)
    (d : C(Round,(space (𝓡 4) W))) (ed : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (d : Round → (space (𝓡 4) W))) {s : S} {a : Round}
    (dual : DualPoint f d s a)
    (B : Patch f) (sm : B.Smooth) (miss : Disjoint (range d) (range B.P))
    {L : Type} [TopologicalSpace L] {e : C(L × ℝ,(space (𝓡 4) W))} {b : Cylinder → L} {U : Set (space (𝓡 4) W)}
    (ad : Adapted B e b U)
    (t : FundamentalGroup W (f v).val) (core : IsCore e b INC f v (Path.refl _) t)
    (nt : t ∉ baseGroup ((INC).comp f) v) (old : t ∈ Old) :
    ∀ (φ : S ≃ₜ S) (A : Track f ((finish (f:=f) B sm ef).comp (homeoMap φ))), ¬ Function.Injective A.map := by
  letI := chart_locallyPathConnected (M:=W) (𝓡 4)
  obtain ⟨C⟩ := chart_subgroupCover (𝓡 4) (f v).val (baseGroup ((INC).comp f) v)
  let g := finish (f:=f) B sm ef
  have eg := finish_emb (f:=f) B sm ef
  let T : Track f g := B.track (B.smooth sm ef.contMDiff).continuous
  let F := C.preferred ((INC).comp f) v (Path.refl _)
  have hf := (C.preferred_spec ((INC).comp f) v (Path.refl _)).2.1
  let Q := T.intoAmbient INC
  let m : EndMark ((INC).comp f) ((INC).comp g) v (Path.refl _) C :=
    ⟨Q.terminalLift C.projection C.covering F hf,Q.terminalLift_projects _ _ _ _,
      Q.homotopic_terminalLift _ _ _ _⟩
  have mt : m.IsMarked Q := rfl
  obtain ⟨D,lab,val⟩ := ad.preferred_value INC (openEmbedding (𝓡 4) W).injective ef v
    (Path.refl _) t core nt C
  have mv : ambientMarkedValue (𝓡 4) C ef eg T = Finsupp.single D 1 := by
    refine Eq.trans (congrArg C.vectorEquiv (continuousQLiftInAmbient_eq INC
      (openEmbedding (𝓡 4) W).isEmbedding T C.projection C.point C.covering F hf
      ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff eg.contMDiff T
      (RelEnds.refl T) (B.generic sm ef))) val
  have inside (x) (hx : label (baseGroup ((INC).comp f) v) x = D.val) : x ∈ Old := by
    obtain ⟨u,hu,w,hw,rfl⟩ := DoubleCoset.eq.mp (lab.symm.trans hx.symm)
    exact Old.mul_mem (Old.mul_mem (sub hu) old) (sub hw)
  have fixed (r) : (T.map (s,r)).1 = d a :=
    ((near_dual B miss (show f s ∈ range d from ⟨a,dual.1.symm⟩)).self_of_nhds r).trans dual.1
  obtain ⟨lift,proj,lf,lg⟩ := lift_marked_dual INC d s a dual.1 m T mt fixed
  have other := finish_dual B sm ef miss dual
  intro φ A inj
  obtain ⟨_,H,_,_,mk,_,emb⟩ := lemma_2_14 (𝓡 4) C ef eg m d ed lift proj dual.2.1
    other.2.1 ⟨s,a,lf⟩ ⟨s,a,lg⟩ (dual.reg ef ed) hn gen pin φ A
  let P := Concat.concat A (reparametrizeTop g φ H)
  have va := (corollary_6_3 (𝓡 4) (𝓡 4) asp M os o (f v).property C ef hn gen pin sub D
    inside).2 g eg m P T mk mt
  have zero : ambientMarkedValue (𝓡 4) C ef eg P = 0 := by
    unfold ambientMarkedValue
    rw [continuousQLiftInAmbient_zero_real _ _ _ _ _ _ _ _ _ _ _ _ (.const _ 0)
      (fun _ _ h => emb inj (congrArg Prod.fst h)),map_zero]
  simp [zero,mv] at va

end SurfaceConcordance.CompactExample
