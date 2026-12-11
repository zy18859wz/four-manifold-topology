import SurfaceConcordance.SevenOriginal
import SurfaceConcordance.SevenFamilyCover

/-! One smooth ambient product and one smooth covering projection for
every positive genus, using the same witnesses for the minimum, the
obstruction formula, and all the lifted isotopies. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic
open Band.Family Filter
open scoped symmDiff
attribute [local instance] productAtlas productManifold

/-- The original product family with all of its compatible lifts in
the fixed cover. Every occurrence of the patches uses the same witness. -/
def OriginalWithLiftsAt [ChartedSpace (Euc 4) (LiftN × Cycle)] [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] (g : ℕ) : Prop :=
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
          let ε := zero_embedding ef
          let F := fun L => member B L disj sm ε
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

theorem original_with_lifts_at [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] [ChartedSpace (Euc 4) (LiftN × Cycle)]
    [IsManifold (𝓡 4) ∞ (LiftN × Cycle)] [SecondCountableTopology (LiftN × Cycle)]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ productProjection) {g : ℕ}
    (family : OriginalAt g) : OriginalWithLiftsAt g := by
  obtain ⟨S,top,lp,haus,comp,pc,sc,ch,sm,o,gen,f,ef,sep,pi,lift,s,Z,t,χ,hz,base,
    det,ker,refl,C,B,disj,smooth,D,wit,other⟩ := family
  letI := top
  letI := lp
  letI := haus
  letI := comp
  letI := pc
  letI := sc
  letI := ch
  letI := sm
  exact ⟨S,top,lp,haus,comp,pc,sc,ch,sm,o,gen,f,ef,sep,pi,lift,s,Z,t,χ,hz,base,
    det,ker,refl,C,B,disj,smooth,D,wit,family_fixed_lifts dp det ker refl wit,other⟩

end GraphBuild.Cyclic
end SurfaceConcordance
