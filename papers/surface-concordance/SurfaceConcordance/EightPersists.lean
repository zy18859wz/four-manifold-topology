import SurfaceConcordance.EightTransport
import SurfaceConcordance.SevenBallRegion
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
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X]
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (Euc 4) Z] [IsManifold (𝓡 4) ∞ Z] [ConnectedSpace Z]
set_option Elab.async false
open GraphBuild.Separation
variable {f : C(S,Z)} {v : S} {B : Patch f}
    {L : Type} [TopologicalSpace L] {e : C(L × ℝ,Z)} {b : Cylinder → L} {U : Set Z}
    {t : FundamentalGroup Z (f v)}
    {F : C(S,X)} {Q : Patch F} {d : C(Round,X)} {s : S} {a : Round}
    {K : Set Z} {V : Set X} {i : Z → X} {O : Set S}

/-- The targets are the actual open interiors of the compact sums. A
permitted attachment deletes interior balls. The boundary stays outside
each of these open sums and the tracks have image in the open interior. -/
def Survives (u w : C(S,X)) : Prop :=
  ∀ (k : ℕ) (R : Fin k → Type)
    [t : ∀ r,TopologicalSpace (R r)] [h : ∀ r,T2Space (R r)]
    [co : ∀ r,ConnectedSpace (R r)] [ch : ∀ r,ChartedSpace (Euc 4) (R r)]
    [mf : ∀ r,IsManifold (𝓡 4) ∞ (R r)] [sc : ∀ r,SecondCountableTopology (R r)]
    (T : ∀ r, Disks 4 Unit (R r)) (ψ : Fin k → Sum.Glue.Rim ≃ₜ Sum.Glue.Rim),
    (∀ r, DiskSmooth (𝓡 4) ((T r).e ())) →
    ∀ (W : Type) [tw : TopologicalSpace W] [cw : ChartedSpace (Euc 4) W]
      [hw : T2Space W] [scw : SecondCountableTopology W]
      [con : ConnectedSpace W] [mw : IsManifold (𝓡 4) ∞ W],
      OrientedAtlas 4 W → ∀ (a b : C(S,W)),
      SmoothSequence (S:=fun _ : Bool => S) (fun r y => if r then w y else u y)
        k R T ψ W (fun r y => if r then b y else a y) →
      ∀ (φ : S ≃ₜ S) (P : Track a (b.comp (homeoMap φ))), ¬ Function.Injective P.map

theorem persists
    (asp : HasContractibleCover Z) (os : OrientedAtlas 2 S)
    {n : ℕ} (hn : 1 ≤ n) (gen : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom f v (Path.refl _)))
    (ad : Adapted B e b U) (core : IsCore e b (ContinuousMap.id Z) f v (Path.refl _) t)
    (nt : t ∉ baseGroup f v)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (ed : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (dual : DualPoint F d s a) (sq : Q.Smooth) (miss : Disjoint (range d) (range Q.P))
    (ci : ∀ x ∈ K,ContinuousAt i x)
    (sub : range f ⊆ K) (ins : range B.P ⊆ K)
    (carry : ∀ z,Q.P z = i (B.P z))
    (acc : AccessOff f F i v O) (vs : v ∉ O) (away : Disjoint (range B.j) O)
    {D : Disks 4 Unit Z} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    (G : Step X D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (off : K ⊆ (range (D.e ()))ᶜ) (ck : IsCompact K) :
    Survives F (finish Q sq ef) := by
  let V := i '' K ∪ range F ∪ range d
  have iv : i '' K ⊆ V := subset_union_left.trans subset_union_left
  have fv : range F ⊆ V := subset_union_right.trans subset_union_left
  have dv : range d ⊆ V := subset_union_right
  have cf := isCompact_range F.continuous
  have cd := isCompact_range d.continuous
  have comp := ((ck.image_of_continuousOn (fun x hx => (ci x hx).continuousWithinAt)).union cf).union cd
  have gap : ∃ z,z ∉ range (D.e ()) ∧ i z ∉ V := by
    letI : CompactSpace Disk4 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have closed := (isCompact_range (D.e ()).continuous).isClosed
    let U := (range (D.e ()))ᶜ \ K
    have ou : IsOpen U := closed.isOpen_compl.sdiff ck.isClosed
    have ne : U.Nonempty := by
      by_contra h
      have eq : K = (range (D.e ()))ᶜ := Subset.antisymm off
        (fun z hz => by_contra fun bad => h ⟨z,hz,bad⟩)
      have op : IsOpen K := eq.symm ▸ closed.isOpen_compl
      have all : K = univ := IsClopen.eq_univ ⟨ck.isClosed,op⟩ ⟨_,sub (mem_range_self v)⟩
      exact off (all.symm ▸ mem_univ (D.e () (origin 4))) (mem_range_self _)
    have ov := l.open_image ou sdiff_subset
    have first := lower_dimensional_image (𝓡 2) (n:=4) (by simp [Euc]) F
      (ef.contMDiff.mdifferentiable (by simp)) _ ov (ne.image i)
    obtain ⟨_,⟨⟨z,hz,rfl⟩,hf⟩,hd⟩ := lower_dimensional_image (𝓡 2) (n:=4)
      (by simp [Euc]) d (ed.contMDiff.mdifferentiable (by simp)) _ (ov.sdiff cf.isClosed) first
    refine ⟨z,hz.1,?_⟩
    rintro ((⟨y,hy,e⟩|h)|h)
    · exact hz.2 ((l.inj G.left.injective (off hy) hz.1 e) ▸ hy)
    · exact hf h
    · exact hd h
  have start := retain_first G eD eT l off gap
  intro k R tr hr co ch mf sc T' ψ' sm W tw cw hw scw con mw o u w seq
  let p := fun r => Classical.choice (inferInstance : Nonempty (R r))
  let path (r) := chart_pathConnected (M:=R r) (𝓡 4)
  let ext (r) := (External.disk_extension (by decide) (𝓡 4) (T' r) (fun _ => sm r)).some
  obtain ⟨j,ret,fix⟩ := seq.retain_open p hr path ext start comp ⟨_,fv (mem_range_self v)⟩ iv
  exact retained_exclusion asp os hn gen pi ad core nt ef ed dual sq miss ci sub ins iv fv dv
    carry acc vs away o ret u w (fix false) (fix true)

end SurfaceConcordance.CompactExample
