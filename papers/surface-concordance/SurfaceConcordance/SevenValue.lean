import SurfaceConcordance.SevenPatchCore
import SurfaceConcordance.SevenReserve
import SurfaceConcordance.GlueSixPersistence
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold
variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace S] [PathConnectedSpace P]
    [LocallyPathConnectedSpace S] {f : C(S,P)}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set P} {v : S}
    {t : ℕ → FundamentalGroup P (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}

abbrev ReadoutSpace := ℝ × ℝ × ℝ
abbrev tripleModel := 𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ))
def flatten3 : ReadoutSpace ≃L[ℝ] Euc 3 := ContinuousLinearEquiv.ofFinrankEq
  (by simp [ReadoutSpace,Euc,Module.finrank_prod])

open Band.Family
def tripleChart (z : Reference) : OpenPartialHomeomorph (Reference) (Euc 3) :=
  (chartAt (ModelProd ℝ (ModelProd ℝ ℝ)) z).trans flatten3.toHomeomorph.toOpenPartialHomeomorph

@[instance_reducible]
def readoutAtlas : ChartedSpace (Euc 3) (Reference) where
  atlas := range tripleChart
  chartAt := tripleChart
  mem_chart_source z := ⟨mem_chart_source _ _,mem_univ _⟩
  chart_mem_atlas := mem_range_self

attribute [local instance] readoutAtlas

theorem readoutManifold :
    IsManifold (𝓡 3) ∞ (Reference) := by
  apply isManifold_of_contDiffOn
  rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩
  have hd := ((contDiffGroupoid ∞ tripleModel).compatible (chart_mem_atlas (ModelProd ℝ (ModelProd ℝ ℝ)) x)
    (chart_mem_atlas (ModelProd ℝ (ModelProd ℝ ℝ)) y)).1
  refine flatten3.contDiff.comp_contDiffOn (hd.comp flatten3.symm.contDiff.contDiffOn ?_)
  intro u hu
  exact ⟨⟨hu.1.1.2,hu.1.2.1⟩,flatten3.symm u,rfl⟩


attribute [local instance] readoutManifold
open CircleCount
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] [T2Space W]
    [T2Space X] [SecondCountableTopology X] [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    {u : C(S,X)} (i : C(X,W)) (hi : Function.Injective i)
    (j : P × Ang → X) (K : Set (P × Ang))
    (cj : ∀ x ∈ K, ContinuousAt j x)
    (sub : range (zero f) ⊆ K) (eq : ∀ z, j (zero f z) = u z)
    (inside : ∀ n, range (B n).P ⊆ K)
    (φ : FundamentalGroup (P × Ang) (zero f v) →* FundamentalGroup W (i (u v)))
    (inj : Function.Injective φ) (loops : CarriesLoops (i ∘ j) K φ)
    (E : ℕ+ → Patch u) (dis : Pairwise fun a b => Disjoint (range (E a).P) (range (E b).P))
    (se : ∀ n, (E n).Smooth) (eu : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ u)
    (carry : ∀ n z, (E n).P z = j ((B n).P z))
    (cov : SubgroupCover (i (u v)) (baseGroup (i.comp u) v))

include cj sub eq inside inj loops carry in
theorem transported_value (wit : SpatialWitness ef Z v t C B disj sm D) :
    ∃ d : ℕ+ ↪ Coordinate (baseGroup (i.comp u) v),
      (∀ n, (d n).val = label _ (φ (up f v (t (idx n))))) ∧
      (∀ n y, label _ y = (d n).val → y ∈ φ.range) ∧
      ∀ L R, vector E dis L R se eu i hi v (Path.refl _) cov =
        ∑ n ∈ L ∆ R, Finsupp.single (d n) 1 := by
  have grp : baseGroup (i.comp u) v = (baseGroup (zero f) v).map φ :=
    loops.subgroup (g:=i.comp u) sub (fun z => congrArg i (eq z))
  let d := D.trans (Six.coordinates _ _ φ inj grp)
  have lab (n) : (d n).val = label _ (φ (up f v (t (idx n)))) :=
    (Six.coordinate_label _ _ φ inj grp (D n) _ (wit.2.2.1 n).symm).symm
  have nt (n) : φ (up f v (t (idx n))) ∉ baseGroup (i.comp u) v :=
    fun a => (d n).property.2 ((lab n).trans ((label_identity_iff _ _).mpr a))
  have data (n) : ∃ r : Scale, Adapted (E n) (readout (E n)) (reference r) (range (E n).P) ∧
      IsCore (readout (E n)) (reference r) i u v (Path.refl _) (φ (up f v (t (idx n)))) := by
    obtain ⟨e,b,O,ad,co⟩ := wit.2.2.2.1 n
    exact CarriesLoops.core_via (j:=j) (g:=u) (B':=E n) i loops cj sub eq
      (inside n) (carry n) (se n) ad co
  choose r ad co using data
  obtain ⟨d',hd,val⟩ := values E dis se eu i hi (fun n => readout (E n))
    (fun n => reference (r n)) (fun n => range (E n).P) v (Path.refl _) cov _ co nt ad
  have same : d' = (d : ℕ+ → _) := funext fun n => Subtype.ext ((hd n).trans (lab n).symm)
  subst d'
  exact ⟨d,lab,fun n => Six.contained _ _ φ inj grp (D n),val⟩

end SurfaceConcordance.GraphBuild.Separation
