import SurfaceConcordance.BandSixAnnulus
import SurfaceConcordance.BandSixCommon
import SurfaceConcordance.ChartConnectivity

/-! The full family construction from common-boundary neat bands in a
three-manifold. All annular coordinates, slides and separated supports
are produced by the proof, with the based spatial cores unchanged. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

open Family CircleCount
variable [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] 
    [SecondCountableTopology S] [CompactSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S]
    {f : C(S,N)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (o : OrientedAtlas 3 N)
    (Z : Set N) (hz : IsClosed Z) (s : S) (base : f s ∈ Z)
    (b : ℕ → Cylinder → N) (bands : ∀ n, NeatBand (b n) (range f))
    (away : ∀ n, Disjoint (b n '' strip) Z)
    (same : ∀ n, b n '' strip ∩ range f = b 0 '' strip ∩ range f)
    (t : ℕ → FundamentalGroup N (f s)) (core : ∀ n, basedCore (b n) f s (t n))
    (nontriv : ∀ n, t n ∉ baseGroup f s)
    (distinct : Function.Injective fun n => label (baseGroup f s) (t n))

include o hz base bands away same core nontriv distinct in
theorem spatial_family (C : SubgroupCover (zero f s) (baseGroup (zero f) s)) :
    let ε := zero_embedding ef
    let i := ContinuousMap.id (N × Ang)
    let a := Path.refl (zero f s)
    ∃ (B : ℕ+ → Patch (zero f))
      (disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P))
      (sm : ∀ j, (B j).Smooth)
      (D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)),
      (∀ n, range (B n).P ⊆ Zᶜ ×ˢ short) ∧
      (∀ n, (D n).val = label _ (up f s (t (idx n)))) ∧
      (∀ n, ∃ (e : C(N × ℝ,N × Ang)) (b' : Cylinder → N) (O : Set (N × Ang)),
        Adapted (B n) e b' O ∧ IsCore e b' i (zero f) s a (up f s (t (idx n)))) ∧
      member B ∅ disj sm ε = zero f ∧
      (∀ L, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (member B L disj sm ε)) ∧
      ∀ L R : Finset ℕ+,
        Generic (track B L R disj sm ε) ∧
        (∀ z, ((track B L R disj sm ε).map z).2 = z.2) ∧
        (∀ r, IsImmersion (𝓡 2) (𝓡 4) ∞
          (fun x => ((track B L R disj sm ε).map (x,r)).1)) ∧
        (∀ x, f x ∈ Z → ∀ r, (track B L R disj sm ε).map (x,r) = (zero f x,r)) ∧
        (∀ k : ConnectedComponents (UnorderedDouble (track B L R disj sm ε).map),
          Nonempty (componentSet k ≃ₜ UnitAddCircle) ∧ IsConnected (orderedOver k)) ∧
        totalCrossings (track B L R disj sm ε) = ((L ∆ R).card : ℕ∞) ∧
        ((track B L R disj sm ε).intoAmbient i).terminalLift C.projection C.covering
          (preferred B disj sm ε i s a C L) (preferred_projects B disj sm ε i s a C L) =
          preferred B disj sm ε i s a C R ∧
        vector B disj L R sm ε i Function.injective_id s a C =
          ∑ n ∈ L ∆ R, Finsupp.single (D n) 1 := by
  obtain ⟨a,hb,sm,si,levelSet,avoid,rim⟩ := rim_chart (bands 0) o
    (isCompact_range f.continuous).isClosed Z hz (away 0)
  exact common_family a hb sm si levelSet Z avoid s base ef o hz b bands away
    (fun n p hp => rim p ((same n) ▸ hp)) t core nontriv distinct C

theorem cover_exists [ConnectedSpace N] :
    Nonempty (SubgroupCover (zero f s) (baseGroup (zero f) s)) :=
  chart_subgroupCover (𝓡 4) _ _

end SurfaceConcordance.GraphBuild.Separation
