import SurfaceConcordance.SevenStabValue
import SurfaceConcordance.SevenCarry

noncomputable section
namespace SurfaceConcordance.Handle
open GraphBuild GraphBuild.Separation
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold readoutAtlas readoutManifold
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

open CircleCount

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] [T2Space W]
    [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ Y]
    {F old : C(S,X)} {u : C(S,Y)} {O : Set S} {K : Set (P × Ang)}
    {k : ℕ} {Q : Fin k → Type} [∀ l,TopologicalSpace (Q l)] {p : ∀ l,Q l}

/-- The marked values after the actual disk replacement and arbitrary
further inclusions, with the original filling homomorphism on based loops. -/
theorem stabilized_value (wit : SpatialWitness ef Z v t C B disj sm D)
    (A : P × Ang → X) (J : X → Y) (i : C(Y,W)) (hi : Function.Injective i)
    (eqo : ∀ y,old y = A (f y,0)) (vs : v ∉ O) (small : O ⊆ f ⁻¹' interior Z)
    (paths : ∀ x y : S,x ∉ O → y ∉ O → ∀ h : Path x y,∃ k : Path x y,
      h.Homotopic k ∧ ∀ r,F (k r) = old (k r))
    (eq : ∀ y,u y = J (F y))
    (ca : ∀ n,∀ x ∈ range (B n).P,ContinuousAt A x)
    (cj : ∀ n,∀ z,ContinuousAt J (A ((B n).P z)))
    (wide : univ ×ˢ short ⊆ K)
    {Old : Subgroup (FundamentalGroup W (i (u v)))}
    (M : Sum.Decomposition W (i (u v)) (P × Ang) (zero f v) Q p Old)
    (loops : CarriesLoops (i ∘ J ∘ A) K M.fillOld.into)
    (E : ℕ+ → Patch u) (dis : Pairwise fun a b => Disjoint (range (E a).P) (range (E b).P))
    (se : ∀ n,(E n).Smooth) (eu : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ u)
    (carry : ∀ n z,(E n).P z = J (A ((B n).P z)))
    (cov : SubgroupCover (i (u v)) (baseGroup (i.comp u) v)) :
    surfaceHom (i.comp u) v (Path.refl _) = M.fillOld.into.comp (surfaceHom (zero f) v (Path.refl _)) ∧
    baseGroup (i.comp u) v = (baseGroup (zero f) v).map M.fillOld.into ∧
    baseGroup (i.comp u) v ≤ Old ∧
    ∃ d : ℕ+ ↪ Coordinate (baseGroup (i.comp u) v),
      (∀ n, (d n).val = label _ (M.fillOld.into (up f v (t (idx n))))) ∧
      (∀ n y, label _ y = (d n).val → y ∈ Old) ∧
      ∀ L R, vector E dis L R se eu i hi v (Path.refl _) cov =
        ∑ n ∈ L ∆ R, Finsupp.single (d n) 1 := by
  have cc (n) : ∀ x ∈ range (B n).P,ContinuousAt (J ∘ A) x := by
    rintro _ ⟨z,rfl⟩
    exact (cj n z).comp (ca n _ (mem_range_self _))
  have acc : AccessOff (zero f) u (J ∘ A) v O := by
    intro z hz η
    obtain ⟨ξ,hξ,h⟩ := paths v z vs hz η
    exact ⟨ξ,hξ,fun r => (congrArg J ((eqo _).symm.trans (h r).symm)).trans (eq _).symm⟩
  have sub : range (zero f) ⊆ K := by
    rintro _ ⟨y,rfl⟩
    exact wide ⟨mem_univ _,short_arc.2.1⟩
  have inside (n) : range (B n).P ⊆ K :=
    fun _ hx => wide ⟨mem_univ _,(wit.2.1 n hx).2⟩
  obtain ⟨hom,grp,d,lab,belongs,val⟩ := transferred_after_disk i hi (J ∘ A) K cc sub O vs
    small acc inside M.fillOld.into (M.fillOld.into_injective M.inj_old) loops E dis se eu carry cov wit
  have old_range : M.fillOld.into.range = Old := M.fillOld.into_range.trans M.marked
  refine ⟨hom,grp,?_,d,lab,fun n y l => old_range ▸ belongs n y l,val⟩
  rw [grp]
  apply le_trans _ (le_of_eq old_range)
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

end SurfaceConcordance.Handle
