import SurfaceConcordance.SevenModified

/-! The graph, the two ambient manifolds, their detecting covers and the framed dual
are fixed before the genus. The choices of patches and of the replacement tube
are fixed before the pair of index sets or any further gluing history. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic GraphBuild.Stabilize Exterior Sum.Glue
open scoped ContDiff Manifold
set_option maxHeartbeats 4200000
set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold sphereAtlas sphereManifold

namespace GraphBuild.Stabilize
open Band.Family Filter
open scoped symmDiff
attribute [local instance] productAtlas productManifold

def FamiliesAt [ChartedSpace (Euc 4) (LiftN × Cycle)] [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    {w : W} {δ : FundamentalGroup W w →* Six.Bit} (E : SubgroupCover w δ.ker)
    [ChartedSpace (Euc 4) E.Total]
    (i : N × Ang → W) (G d : C(Round,W)) (a b : Round) (g : ℕ) : Prop :=
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      ∃ lp : LocallyPathConnectedSpace S, letI := lp
      ∃ haus : T2Space S, letI := haus
      ∃ comp : CompactSpace S, letI := comp
      ∃ pc : PathConnectedSpace S, letI := pc
      ∃ sc : SecondCountableTopology S, letI := sc
      ∃ chS : ChartedSpace (Euc 2) S, letI := chS
      ∃ sm : IsManifold (𝓡 2) ∞ S, letI := sm
      Nonempty (OrientedAtlas 2 S) ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ (f : C(S,N)) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f), IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (s : S) (Z : Set N) (t : ℕ → FundamentalGroup N (f s))
          (χ : FundamentalGroup N (f s) →* DihedralGroup 0),
          IsClosed Z ∧ f s ∈ interior Z ∧ DetectsAt (f s) χ ∧ baseGroup f s ≤ χ.ker ∧
          (∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
          ∃ (C : SubgroupCover (zero f s) (baseGroup (zero f) s))
            (B : ℕ+ → Patch (zero f))
            (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
            (sm : ∀ j, (B j).Smooth)
            (D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)),
          SpatialWitness ef Z s t C B disj sm D ∧ FixedLifts ef s B disj sm χ ∧
          Handle.ModifiedFamily E i G d a b f ef s Z B disj sm ∧
          let ε := zero_embedding ef
          let F := fun L => member B L disj sm ε
          Persists F ∧ CoverPersists s F ∧
          Subgroup.normalizer (baseGroup f s : Set _) = baseGroup f s ∧
          Function.Injective (surfaceHom (zero f) s (Path.refl (zero f s))) ∧
          baseGroup (zero f) s ≠ ⊤ ∧ ¬ (baseGroup (zero f) s).Normal ∧
          (∀ L, Function.Injective (FundamentalGroup.map (F L) s) ∧
            ∃ a : Path (zero f s) (F L s), (∀ r, a r = zero f s) ∧
              surfaceHom (F L) s a = surfaceHom (zero f) s (Path.refl (zero f s))) ∧
          ∀ L R : Finset ℕ+,
            cW (F L) (F R) = ((L ∆ R).card : ℕ∞) ∧
            IsLeast (imageCounts (F L) (F R)) ((L ∆ R).card : ℕ∞) ∧
            (L ≠ R → ∀ φ : S ≃ₜ S,
              (∀ A : Track (F L) ((F R).comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
              (∀ A : Track (zeroSection (E:=ℝ) (F L)) (zeroSection (E:=ℝ) ((F R).comp (homeoMap φ))),
                ¬ Function.Injective A.map) ∧
              (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) (F L))
                  (zeroSection (E:=AddCircle (1:ℝ)) ((F R).comp (homeoMap φ))),
                ¬ Function.Injective A.map)) ∧
            ∃ U : C(S × I,(N × Ang) × Euc 2), ContMDiff (cyl 2) planeModel ∞ U ∧
              (∀ᶠ r in 𝓝 (0:I), ∀ x, U (x,r) = (F L x,0)) ∧
              (∀ᶠ r in 𝓝 (1:I), ∀ x, U (x,r) = (F R x,0)) ∧
              ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => U (x,r))

end GraphBuild.Stabilize
end SurfaceConcordance

