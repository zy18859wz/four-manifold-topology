import SurfaceConcordance.SevenStab
import SurfaceConcordance.SevenStabDual
import SurfaceConcordance.SevenDualProducts
import SurfaceConcordance.SevenRotateWitness
noncomputable section
namespace SurfaceConcordance.Handle
open GraphBuild GraphBuild.Separation Exterior
open SmoothInterior CircleCount
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 4700000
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


variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W]
    [SecondCountableTopology W] [ConnectedSpace W] [IsManifold (𝓡 4) ∞ W]
    {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)] [∀ r,T2Space (R r)]
    {p : ∀ r,R r}
local notation "X₀" => space (𝓡 4) W
local notation "incl" => SmoothInterior.inclusion (𝓡 4) W
local instance interiorCharts : ChartedSpace (Euc 4) X₀ := euclidean (𝓡 4) W
local instance interiorSmooth : IsManifold (𝓡 4) ∞ X₀ := manifold (𝓡 4) W


variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    {old F : C(S,X)} {d : C(Round,X)} {s : S} {a : Round}
    {η : Path v s} {O H : Set S} {K : Set (P × Ang)}
    {B' : ℕ+ → Patch F}
    {dis' : Pairwise fun l k => Disjoint (range (B' l).P) (range (B' k).P)}
    {sm' : ∀ l,(B' l).Smooth} {eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F}

/-- All image tracks, with the fixed replacement disk and actual
transported sphere. The two endpoints can be any two family members. -/
theorem stabilized_minimum (wit : SpatialWitness ef Z v t C B disj sm D)
    (os : OrientedAtlas 2 S) (o : InteriorOrientation (𝓡 4) W)
    (asph : HasContractibleCover (P × Ang))
    (pi : Function.Injective (FundamentalGroup.map f v)) {n : ℕ} (hn : 1 ≤ n)
    (gen : HasSurfaceGenus v n)
    (A : P × Ang → X) (eqo : ∀ y,old y = A (f y,0)) (vs : v ∉ O)
    (small : O ⊆ f ⁻¹' interior Z)
    (paths : ∀ x y : S,x ∉ O → y ∉ O → ∀ h : Path x y,∃ k : Path x y,
      h.Homotopic k ∧ ∀ r,F (k r) = old (k r))
    (ca : ∀ l,∀ x ∈ range (B l).P, ContinuousAt A x)
    (patches : ∀ l,(B' l).j = (B l).j ∧ (B' l).active = (B l).active ∧
      ∀ z,(B' l).P z = A ((B l).P z))
    (all : FamilyConclusion B' dis' sm' eF old d v s a η H)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (j : X → X₀) (U : Set X) (inj : InjOn j U)
    (loc : ∀ x ∈ U,IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (sub : range F ⊆ U) (inside : ∀ l,range (B' l).P ⊆ U) (sd : range d ⊆ U)
    (u : C(S,X₀)) (eu : InteriorEmbedding (𝓡 4) u) (eq : ∀ y,u y = j (F y))
    (wide : univ ×ˢ short ⊆ K)
    {Old : Subgroup (FundamentalGroup W (u v).val)}
    (M : Sum.Decomposition W (u v).val (P × Ang) (zero f v) R p Old)
    (loops : CarriesLoops (incl ∘ j ∘ A) K M.fillOld.into)
    (E : ℕ+ → Patch u) (de : Pairwise fun x y => Disjoint (range (E x).P) (range (E y).P))
    (se : ∀ l, (E l).Smooth)
    (patch : ∀ l,(E l).j = (B' l).j ∧ (E l).active = (B' l).active ∧
      ∀ z,(E l).P z = j ((B' l).P z))
    (mem : ∀ L x,member E L de se eu x = j (member B' L dis' sm' eF x))
    (tr : ∀ L J z,(track E L J de se eu).map z =
      Prod.map j id ((track B' L J dis' sm' eF).map z))
    (L J : Finset ℕ+) :
    let a := member E L de se eu
    let b := member E J de se eu
    interiorMinimum (𝓡 4) a b = ((L ∆ J).card : ℕ∞) ∧
    IsLeast (imageCounts a b) ((L ∆ J).card : ℕ∞) ∧
    (L ≠ J → ∀ ψ : S ≃ₜ S,
      (∀ A : Track a (b.comp (homeoMap ψ)), ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=ℝ) a) (zeroSection (E:=ℝ) (b.comp (homeoMap ψ))),
        ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) a)
        (zeroSection (E:=AddCircle (1:ℝ)) (b.comp (homeoMap ψ))), ¬ Function.Injective A.map)) := by
  let i := incl
  have away (l) : v ∉ (E l).active := by
    rw [(patch l).2.1,(patches l).2.1]
    exact wit.1 l
  have carry (l z) : (E l).P z = j (A ((B l).P z)) :=
    ((patch l).2.2 z).trans (congrArg j ((patches l).2.2 z))
  have cj (l z) : ContinuousAt j (A ((B l).P z)) := by
    rw [← (patches l).2.2 z]
    exact (loc _ (inside l (mem_range_self z))).contMDiffAt.continuousAt
  obtain ⟨cov⟩ := chart_subgroupCover (𝓡 4) (u v).val (baseGroup (i.comp u) v)
  obtain ⟨hom,_,subOld,d₀,_,oldD,val⟩ := stabilized_value wit A j i
    (openEmbedding (𝓡 4) W).injective eqo vs small paths eq ca cj wide M loops E de se eu carry cov
  have pin : Function.Injective (surfaceHom (i.comp u) v (Path.refl (u v).val)) := by
    erw [hom]
    exact (M.fillOld.into_injective M.inj_old).comp (Rotate.horizontal_inj pi)
  let h := image_member E de L se eu i v away
  let bL := constant_access E de L se eu i v away
  have pinL : Function.Injective (surfaceHom (i.comp (member E L de se eu)) v bL) := by
    rw [← hom_member E de L se eu i v away]
    exact pin
  have subL : surfaceImage (i.comp (member E L de se eu)) v bL ≤ Old := h ▸ subOld
  obtain ⟨m,mk,_⟩ := family_marked E de L J se eu i v away cov
  have mv := ambient_sum (𝓡 4) E de L J se eu v away cov d₀ (val L J)
  let D' := protectedMap j U loc d sd
  obtain ⟨ed,dual,fixed⟩ := protected_dual all hd j U inj loc sub inside sd mem tr
  obtain ⟨liftD,projD,atF,atG⟩ := lift_marked_dual i D' s a (dual L).1 m
    (track E L J de se eu) mk (fixed L J)
  exact dual_minimum_products (𝓡 4) (𝓡 4) asph M os o (u v).property (remarked cov h)
    (member_embedding E de L se eu) (member_embedding E de J se eu) m hn gen pinL subL
    (transportCoordinates h d₀) (transport_old h d₀ Old oldD) L J (track E L J de se eu)
    mk mv D' ed liftD projD (dual L).2.1 (dual J).2.1 ⟨s,a,atF⟩ ⟨s,a,atG⟩ (dual L).2.2
    (generic E de L J se eu) (count E de L J se eu)

end SurfaceConcordance.Handle
