import SurfaceConcordance.SevenLifts
import SurfaceConcordance.SevenFamilyCover
import SurfaceConcordance.SevenStabCore

/-! Carry the actual odd cores through the surgery disk. The marking in
the extended cover is computed from the path starting at the single
original basepoint, independently of which surface is being used. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Geometric Set Topology CategoryTheory Separation Manifold
open Band.Family
open Sum.Glue.Six (oddBit productBit sectionN Bit)
open scoped Classical ContDiff Manifold
set_option linter.concreteInstances false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x x' : X} {y y' : Y}

def accessHom (u : Path x x') : FundamentalGroup X x' →* FundamentalGroup X x where
  toFun := rebaseLoop u
  map_one' := by apply End.ext; simp [rebaseLoop]
  map_mul' g h := by apply End.ext; simp [rebaseLoop,Category.assoc]

theorem access_symm (u : Path x x') (g : FundamentalGroup X x) :
    accessHom u (accessHom u.symm g) = g := by
  apply End.ext
  change arr u ≫ (arr u.symm ≫ g.asHom ≫ inv (arr u.symm)) ≫ inv (arr u) = g.asHom
  have h : arr u.symm = inv (arr u) := by rw [← Groupoid.inv_eq_inv]; rfl
  simp [h,Category.assoc]

theorem access_loop (u : Path x x') (p : Path x' x') :
    accessHom u (FundamentalGroup.fromPath ⟦p⟧) = basedLoop (u.trans p) u := by
  apply End.ext
  change arr u ≫ arr p ≫ inv (arr u) = (arr u ≫ arr p) ≫ inv (arr u)
  rw [Category.assoc]

theorem move_access {j : X → Y} {K : Set X} {φ : FundamentalGroup X x →* FundamentalGroup Y y}
    (h : CarriesLoops j K φ) {u : Path x x'} {v : Path y y'} (a : Across j K u v) :
    ∃ σ : FundamentalGroup X x' →* FundamentalGroup Y y', CarriesLoops j K σ ∧
      ∀ z, rebaseLoop v (σ z) = φ (rebaseLoop u z) := by
  let σ := (accessHom v.symm).comp (φ.comp (accessHom u))
  refine ⟨σ,?_,fun z => access_symm v _⟩
  intro p q sub eq
  have b : Across j K p q := fun t => ⟨sub t,eq t⟩
  change accessHom v.symm (φ (accessHom u (FundamentalGroup.fromPath ⟦p⟧))) = _
  rw [access_loop,h.based (a.trans b) a,← access_loop]
  simpa only [Path.symm_symm] using access_symm v.symm (FundamentalGroup.fromPath ⟦q⟧)
end

variable {S W : Type} [TopologicalSpace S] [TopologicalSpace W]
    {f : C(S,N)} {s : S} {χ : FundamentalGroup N (f s) →* DihedralGroup 0}
    [SecondCountableTopology N] [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S]
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set N}
    {t : ℕ → FundamentalGroup N (f s)}
    {C : SubgroupCover (zero f s) (baseGroup (zero f) s)} {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P)}
    {sm : ∀ j, (B j).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)}
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

def CompatibleLifts {w : W} {ψ : FundamentalGroup W w →* Bit}
    (E : SubgroupCover w ψ.ker) [ChartedSpace (Euc 4) E.Total]
    {g : C(S,W)} (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (T : ℕ+ → Patch g)
    (d : Pairwise fun k l => Disjoint (range (T k).P) (range (T l).P))
    (m : ∀ k, (T k).Smooth) (s : S) : Prop :=
  ∃ (b : Path w (g s)) (U : Finset ℕ+ → C(S,E.Total)),
    (∀ L, (E.projection : E.Total → W) ∘ U L = member T L d m eg) ∧
    (∀ L, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (U L)) ∧
    U ∅ s = (preferredPoint E.projection E.covering E.point g s (b.cast E.over rfl)).val ∧
    ((∀ n, s ∉ (T n).active) → ∀ L, U L s = U ∅ s) ∧
    ∀ L R, ∃ A : C(S × I,E.Total), (∀ z, E.projection (A z) = draw T L R z) ∧
      (∀ z, A (z,0) = U L z) ∧ (∀ z, A (z,1) = U R z) ∧
      ContMDiff (cyl 2) (𝓡 4) ∞ A ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => A (z,r))

theorem stabilized_lifts
    (detect : DetectsAt (f s) χ) (ker : baseGroup f s ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (data : SpatialWitness ef Z s t C B disj sm D)
    (j : N × Ang → W) (K : Set (N × Ang)) (incl : univ ×ˢ short ⊆ K)
    (cont : ∀ z ∈ K, ContinuousAt j z) {w : W} (base : j (baseN,0) = w)
    (φ : FundamentalGroup (N × Ang) (baseN,0) →* FundamentalGroup W w)
    (loops : CarriesLoops j K φ) (ψ : FundamentalGroup W w →* Bit)
    (ext : ψ.comp φ = productBit) (E : SubgroupCover w ψ.ker)
    [ChartedSpace (Euc 4) E.Total] [IsManifold (𝓡 4) ∞ E.Total]
    [SecondCountableTopology E.Total] [T2Space E.Total]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection)
    {g : C(S,W)} (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (T : ℕ+ → Patch g)
    (d : Pairwise fun k l => Disjoint (range (T k).P) (range (T l).P))
    (m : ∀ k, (T k).Smooth) (O : Set S) (hs : s ∉ O)
    (away : ∀ n, Disjoint (range (B n).j) O) (acc : AccessOff (zero f) g j s O)
    (carry : ∀ n z, (T n).P z = j ((B n).P z)) :
    CompatibleLifts E eg T d m s := by
  obtain ⟨a,ha⟩ := detect
  obtain ⟨_,small,_,adapt,_⟩ := data
  let A : Path (baseN,(0:Cycle)) (zero f s) := a.map sectionN.continuous
  have sub : range (zero f) ⊆ K := by
    rintro _ ⟨z,rfl⟩
    exact incl ⟨mem_univ _,short_arc.2.1⟩
  have inside (n) : range (B n).P ⊆ K :=
    fun _ hz => incl ⟨mem_univ _,(small n hz).2⟩
  obtain ⟨p,_,hp⟩ := acc s hs (Path.refl s)
  have es : j (zero f s) = g s := by simpa only [p.source] using hp 0
  have asub (r : I) : A r ∈ K := incl ⟨mem_univ _,short_arc.2.1⟩
  let b := partialPath j K cont A asub base es
  have ac : Across j K A b := fun r => ⟨asub r,rfl⟩
  obtain ⟨σ,hσ,rel⟩ := move_access loops ac
  have compatible (u) : ψ (rebaseLoop b (σ u)) = productBit (rebaseLoop A u) :=
    (congrArg ψ (rel u)).trans (DFunLike.congr_fun ext _)
  have hmap := hσ.after_disk (ContinuousMap.id W) (j:=j) sub hs acc
  rw [map_at_refl,map_at_refl] at hmap
  have kill : surfaceImage g s b ≤ ψ.ker := by
    rintro _ ⟨v,rfl⟩
    have h : FundamentalGroup.map g s v = σ (FundamentalGroup.map (zero f) s v) :=
      DFunLike.congr_fun hmap v
    change ψ (rebaseLoop b (FundamentalGroup.map g s v)) = 1
    rw [h,compatible]
    exact rebased_surface a ha ker ⟨v,rfl⟩
  have cores (n) : ∃ (e : C(Reference × ℝ,W)) (r : Cylinder → Reference)
      (U : Set W) (u : FundamentalGroup W w), Adapted (T n) e r U ∧
      IsCore e r (ContinuousMap.id _) g s b u ∧ ψ u = oddBit := by
    obtain ⟨e,r,Z,ad,co⟩ := adapt n
    obtain ⟨u,adapt',core⟩ := hσ.core_after_disk (ContinuousMap.id W) (j:=j)
      (fun z hz => cont z (inside n hz)) sub (away n) acc (inside n) (carry n) (m n) ad co
    refine ⟨_,_,_,_,adapt',rebase_core (f:=g) (s:=s) b core,?_⟩
    exact (compatible (up f s (t (idx n)))).trans ((rebased_value a ha (t (idx n))).trans
      (by rw [refl]; rfl))
  obtain ⟨U,proj,start,iso⟩ := Sum.Glue.Six.preferred_family T d m eg
    (ContinuousMap.id _) s b ψ E kill cores IsSmoothEmbedding.id dp
  refine ⟨b,U,proj,?_,start,?_,iso⟩
  · intro L
    obtain ⟨H,_,src,_,_,emb⟩ := iso L L
    have h : (fun x => H (x,0)) = (U L : S → E.Total) := funext src
    rw [← h]
    exact emb 0
  · intro fixed L
    obtain ⟨H,over,src,dst,_⟩ := iso ∅ L
    have stat : (fun r : I => H (s,r)) = (fun _ => U ∅ s) := by
      apply E.covering.eq_of_comp_eq (H.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const _ 0 (src s)
      funext r
      exact (over (s,r)).trans ((base_fixed T ∅ L s fixed r).trans
        ((base_fixed T ∅ ∅ s fixed 0).symm.trans (congrFun (proj ∅) s).symm))
    exact (dst s).symm.trans (congrFun stat 1)

end SurfaceConcordance.GraphBuild.Cyclic
