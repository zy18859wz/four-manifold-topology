import SurfaceConcordance.EightExclusion
import SurfaceConcordance.EightFurther
import SurfaceConcordance.SevenFactor
import SurfaceConcordance.SevenWhole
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
variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W] [ConnectedSpace W]
set_option Elab.async false
open GraphBuild.Separation
variable {f : C(S,Z)} {v : S} {B : Patch f}
    {L : Type} [TopologicalSpace L] {e : C(L × ℝ,Z)} {b : Cylinder → L} {U : Set Z}
    {t : FundamentalGroup Z (f v)}
    {F : C(S,X)} {Q : Patch F} {d : C(Round,X)} {s : S} {a : Round}
    {K : Set Z} {V : Set X} {i : Z → X} {O : Set S}
local notation "W₀" => space (𝓡 4) W
local notation "ιW" => SmoothInterior.inclusion (𝓡 4) W
local instance openCharts : ChartedSpace (Euc 4) W₀ := euclidean (𝓡 4) W
local instance openSmooth : IsManifold (𝓡 4) ∞ W₀ := manifold (𝓡 4) W
local instance openConn : ConnectedSpace W₀ := interiorConnected (𝓡 4)
open GraphBuild.Separation

theorem retained_exclusion
    (asp : HasContractibleCover Z) (os : OrientedAtlas 2 S)
    {n : ℕ} (hn : 1 ≤ n) (gen : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom f v (Path.refl _)))
    (ad : Adapted B e b U) (core : IsCore e b (ContinuousMap.id Z) f v (Path.refl _) t)
    (nt : t ∉ baseGroup f v)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (ed : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (dual : DualPoint F d s a) (sq : Q.Smooth) (miss : Disjoint (range d) (range Q.P))
    (ci : ∀ x ∈ K,ContinuousAt i x)
    (sub : range f ⊆ K) (ins : range B.P ⊆ K) (iv : i '' K ⊆ V)
    (fv : range F ⊆ V) (dv : range d ⊆ V)
    (carry : ∀ z,Q.P z = i (B.P z))
    (acc : AccessOff f F i v O) (vs : v ∉ O) (away : Disjoint (range B.j) O)
    (o : OrientedAtlas 4 W) {j : X → W} (ret : Retained K i V j)
    (u w : C(S,W)) (left : ∀ y,j (F y) = u y) (right : ∀ y,j (finish Q sq ef y) = w y) :
    ∀ (φ : S ≃ₜ S) (A : Track u (w.comp (homeoMap φ))), ¬ Function.Injective A.map := by
  letI := chart_pathConnected (M:=Z) (𝓡 4)
  let J := place ∘ j
  obtain ⟨inj,loc⟩ := into_whole j V ret.1 ret.2.1
  have qi : range Q.P ⊆ V := by
    rintro _ ⟨z,rfl⟩
    exact iv ⟨_,ins (mem_range_self z),(carry z).symm⟩
  let g := protectedMap J V loc F fv
  let D := protectedMap J V loc d dv
  obtain ⟨eg,E,se,_,eq,_,ends⟩ := moved_patch Q sq ef J V inj loc fv qi
  have hd := protected_embedding J V inj loc ed dv
  have hit : DualPoint g D s a := by
    refine ⟨congrArg J dual.1,?_,dual_change (a:=F ∘ Prod.fst) (b:=d ∘ Prod.snd) J
      (loc _ (fv (mem_range_self s))) dual.1 (ef.contMDiff.comp contMDiff_fst)
      (ed.contMDiff.comp contMDiff_snd) dual.2.2⟩
    have agree (y r) (h : g y = D r) : F y = d r :=
      inj (fv (mem_range_self _)) (dv (mem_range_self _)) h
    rintro _ ⟨⟨x,rfl⟩,⟨r,hr⟩⟩ _ ⟨⟨y,rfl⟩,⟨p,hp⟩⟩
    exact congrArg J (dual.2.1 ⟨mem_range_self x,⟨r,(agree x r hr.symm).symm⟩⟩
      ⟨mem_range_self y,⟨p,(agree y p hp.symm).symm⟩⟩)
  have off : Disjoint (range D) (range E.P) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact disjoint_left.mp miss (mem_range_self x)
      ⟨y,inj (qi (mem_range_self y)) (dv (mem_range_self x)) ((eq y).symm.trans h)⟩
  have ac : AccessOff f g (J ∘ i) v O := by
    intro y hy η
    obtain ⟨r,hr,h⟩ := acc y hy η
    exact ⟨r,hr,fun t => congrArg J (h t)⟩
  have base : j (i (f v)) = (g v).val := by
    obtain ⟨r,_,h⟩ := acc v vs (Path.refl v)
    exact congrArg j (show i (f v) = F v by simpa only [r.source] using h 0)
  obtain ⟨m,R,Old,M,loops⟩ := ret.factor iv (fun x hx => (ci x hx).continuousWithinAt)
    (sub (mem_range_self v)) base
  have h := CarriesLoops.after_disk (j:=J ∘ i) (g:=g) ιW loops sub vs ac
  have grp := CarriesLoops.subgroup_after_disk (j:=J ∘ i) (g:=g) ιW loops sub vs ac
  have pin : Function.Injective (surfaceHom ((ιW).comp g) v (Path.refl _)) := by
    rw [h]
    exact (M.fillOld.into_injective M.inj_old).comp pi
  have inside : baseGroup ((ιW).comp g) v ≤ Old := by
    rw [baseGroup,grp]
    apply le_trans _ (le_of_eq (M.fillOld.into_range.trans M.marked))
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have non : M.fillOld.into t ∉ baseGroup ((ιW).comp g) v := by
    rw [baseGroup,grp]
    rintro ⟨x,hx,hxt⟩
    exact nt ((M.fillOld.into_injective M.inj_old hxt) ▸ hx)
  have old : M.fillOld.into t ∈ Old := by
    exact (le_of_eq (M.fillOld.into_range.trans M.marked)) (show M.fillOld.into t ∈ M.fillOld.into.range from ⟨_,rfl⟩)
  have cont (x) (hx : x ∈ range B.P) : ContinuousAt (J ∘ i) x :=
    (loc _ (iv (mem_image_of_mem i (ins hx)))).contMDiffAt.continuousAt.comp (ci x (ins hx))
  obtain ⟨r,ad',co⟩ := CarriesLoops.core_after_disk (j:=J ∘ i) (g:=g) (B':=E) ιW loops
    cont sub away ac ins (fun z => (eq z).trans (congrArg J (carry z))) se ad core
  obtain ⟨ow⟩ := interior_orientation o
  have bad := single_exclusion M asp os ow hn gen eg pin inside D hd hit E se off ad' _ co non old
  let ψ : C(W,W₀) := ⟨place,(fullInterior W).continuous⟩
  have gl : g = ψ.comp u := ContinuousMap.ext fun y => congrArg place (left y)
  have gr : finish E se eg = ψ.comp w := ContinuousMap.ext fun y =>
    (ends y).trans (congrArg place (right y))
  intro φ A hi
  have bad' := bad φ
  rw [gr,gl] at bad'
  exact bad' (A.intoAmbient ψ) (fun x y hxy => hi ((intoAmbient_eq_iff ψ
    (fullInterior W).injective A x y).mp hxy))

end SurfaceConcordance.CompactExample
