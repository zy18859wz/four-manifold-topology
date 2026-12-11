import SurfaceConcordance.SevenFamily
import SurfaceConcordance.FamilyAmbient
import SurfaceConcordance.SevenDetector
import SurfaceConcordance.SevenFixedProjection

/-! The concrete pullback double cover works for every family. Each
track lifts to an isotopy with both ends specified by a common choice
of lift for each index. The initial lift uses the actual access path. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Geometric Set Topology CategoryTheory Separation Manifold
open Band.Family (member draw)
open Sum.Glue.Six (oddBit productBit sectionN)
open scoped Classical ContDiff Manifold
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold

theorem map_rebaseLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} (j : C(X,Y)) (a : Path x y) (g : FundamentalGroup X y) :
    FundamentalGroup.map j x (rebaseLoop a g) =
      rebaseLoop (a.map j.continuous) (FundamentalGroup.map j y g) := by
  apply End.ext
  change (FundamentalGroupoid.map j).map (arr a ≫ g.asHom ≫ inv (arr a)) = _
  rw [Functor.map_comp,Functor.map_comp,Functor.map_inv]
  rfl

theorem rebase_core {X M S : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace S] {e : C(M × ℝ,X)} {b : Cylinder → M} {f : C(S,X)} {s : S}
    {x : X} (a : Path x (f s)) {g : FundamentalGroup X (f s)}
    (core : IsCore e b (ContinuousMap.id X) f s (Path.refl (f s)) g) :
    IsCore e b (ContinuousMap.id X) f s a (rebaseLoop a g) := by
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  refine ⟨z,η,r,c,hr,hc,?_⟩
  apply End.ext
  let v := η.map f.continuous
  let j := ((Path.refl (f s)).trans v).trans r
  let k := (a.trans v).trans r
  change arr a ≫ (arr (j.trans c) ≫ inv (arr j)) ≫ inv (arr a) =
    arr (k.trans c) ≫ inv (arr k)
  have tr {x y z : X} (u : Path x y) (w : Path y z) :
      arr (u.trans w) = arr u ≫ arr w := rfl
  have id (y : X) : arr (Path.refl y) = 𝟙 _ := rfl
  simp only [j,k,tr,id,Category.id_comp,IsIso.inv_comp,Category.assoc]

variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {s : S}
    {χ : FundamentalGroup N (f s) →* DihedralGroup 0}

theorem rebased_value (a : Path baseN (f s))
    (ha : ∀ g, χ g = detector (rebaseLoop a g)) (g : FundamentalGroup N (f s)) :
    productBit (rebaseLoop (a.map sectionN.continuous) (up f s g)) =
      Sum.Glue.Six.reflection (χ g) := by
  change productBit (rebaseLoop (a.map sectionN.continuous)
    (FundamentalGroup.map sectionN (f s) g)) = _
  rw [← map_rebaseLoop,Sum.Glue.Six.section_value,ha]

theorem rebased_surface (a : Path baseN (f s))
    (ha : ∀ g, χ g = detector (rebaseLoop a g)) (ker : baseGroup f s ≤ χ.ker) :
    surfaceImage (zero f) s (a.map sectionN.continuous) ≤ productBit.ker := by
  rintro _ ⟨g,rfl⟩
  have hg : χ (FundamentalGroup.map f s g) = 1 := ker ⟨g,bare f s g⟩
  change productBit (rebaseLoop (a.map sectionN.continuous)
    (FundamentalGroup.map (sectionN.comp f) s g)) = 1
  rw [Qiao.map_comp]
  exact (rebased_value a ha _).trans (by rw [hg,map_one])

variable [SecondCountableTopology N] [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S]
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set N}
    {t : ℕ → FundamentalGroup N (f s)}
    {C : SubgroupCover (zero f s) (baseGroup (zero f) s)} {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P)}
    {sm : ∀ j, (B j).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)}

def FixedLifts [ChartedSpace (Euc 4) (LiftN × Cycle)]
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (s : S)
    (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P))
    (sm : ∀ j, (B j).Smooth) (χ : FundamentalGroup N (f s) →* DihedralGroup 0) : Prop :=
  ∃ (a : Path baseN (f s)) (U : Finset ℕ+ → C(S,LiftN × Cycle)),
    (∀ g, χ g = detector (rebaseLoop a g)) ∧
    (∀ L, (productProjection : LiftN × Cycle → N × Cycle) ∘ U L =
      member B L disj sm (zero_embedding ef)) ∧
    (∀ L, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (U L)) ∧
    (∀ L, U L s = (preferredPoint productProjection product_cover fixedPoint
      (zero f) s (a.map sectionN.continuous)).val) ∧
    ∀ L R, ∃ A : C(S × I,LiftN × Cycle), (∀ z, productProjection (A z) = draw B L R z) ∧
      (∀ z, A (z,0) = U L z) ∧ (∀ z, A (z,1) = U R z) ∧
      ContMDiff (cyl 2) (𝓡 4) ∞ A ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => A (z,r))

theorem family_fixed_lifts [ChartedSpace (Euc 4) (LiftN × Cycle)]
    [IsManifold (𝓡 4) ∞ (LiftN × Cycle)]
    [SecondCountableTopology (LiftN × Cycle)]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ productProjection)
    (detect : DetectsAt (f s) χ) (ker : baseGroup f s ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (w : SpatialWitness ef Z s t C B disj sm D) :
    FixedLifts ef s B disj sm χ := by
  obtain ⟨a,ha⟩ := detect
  obtain ⟨away,_,_,adapt,_⟩ := w
  let A : Path (baseN,(0:Cycle)) (zero f s) := a.map sectionN.continuous
  have cores (n) : ∃ (e : C(N × ℝ,N × Ang)) (b : Cylinder → N)
      (O : Set (N × Ang)) (u : FundamentalGroup (N × Ang) (baseN,0)),
      Adapted (B n) e b O ∧ IsCore e b (ContinuousMap.id _) (zero f) s A u ∧
        productBit u = oddBit := by
    obtain ⟨e,b,O,ad,co⟩ := adapt n
    exact ⟨e,b,O,rebaseLoop A (up f s (t (idx n))),ad,rebase_core (f:=zero f) (s:=s) A co,(rebased_value a ha (t (idx n))).trans
      (by rw [refl]; rfl)⟩
  obtain ⟨U,proj,start,iso⟩ := Sum.Glue.Six.preferred_family B disj sm (zero_embedding ef)
    (ContinuousMap.id _) s A productBit fixedCharacterCover (rebased_surface a ha ker)
    cores IsSmoothEmbedding.id dp
  refine ⟨a,U,ha,proj,?_,?_,iso⟩
  · intro L
    obtain ⟨H,_,src,_,_,emb⟩ := iso L L
    have h : (fun x => H (x,0)) = (U L : S → LiftN × Cycle) := funext src
    rw [← h]
    exact emb 0
  · intro L
    obtain ⟨H,over,src,dst,_⟩ := iso ∅ L
    have stat : (fun r : I => H (s,r)) = (fun _ => U ∅ s) := by
      apply product_cover.eq_of_comp_eq (H.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const _ 0 (src s)
      funext r
      exact (over (s,r)).trans ((Band.Family.base_fixed B ∅ L s away r).trans
        ((Band.Family.base_fixed B ∅ ∅ s away 0).symm.trans (congrFun (proj ∅) s).symm))
    exact (dst s).symm.trans ((congrFun stat 1).trans start)

/-- Choose the smooth structure on the explicit connected covering once.
It does not depend on a surface, its basepoint or its genus. -/
theorem fixed_smooth_cover :
    PathConnectedSpace (LiftN × Cycle) ∧ T2Space (LiftN × Cycle) ∧
    SecondCountableTopology (LiftN × Cycle) ∧ IsCoveringMap productProjection ∧
    (∀ y, Nat.card (productProjection ⁻¹' {y}) = 2) ∧
    ∃ ch : ChartedSpace (Euc 4) (LiftN × Cycle), letI := ch
      IsManifold (𝓡 4) ∞ (LiftN × Cycle) ∧
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ productProjection := by
  have two (y) : Nat.card (productProjection ⁻¹' {y}) = 2 :=
    (Nat.card_congr (product_sheets y)).trans (Nat.card_fin 2)
  obtain ⟨t,sc⟩ := Sum.Glue.Six.topology_cover productProjection product_cover two
  exact ⟨product_connected,t,sc,product_cover,two,
    Sum.Glue.Six.smooth_cover productProjection product_cover.isLocalHomeomorph⟩


end SurfaceConcordance.GraphBuild.Cyclic
