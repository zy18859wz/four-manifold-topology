import SurfaceConcordance.BandSixDisplace

/-! From spatial bands on one rim to the family and the exact obstruction.
No separation, product compatibility, or four-dimensional construction is
included amongst the hypotheses. -/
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
    [T2Space N]
    {f : C(S,N)}
    (ann : OpenPartialHomeomorph N Model) (hb : block ⊆ ann.target)
    (sm : ContMDiffOn (𝓡 3) mc ∞ ann ann.source)
    (si : ContMDiffOn mc (𝓡 3) ∞ ann.symm ann.target)
    (levelSet : ∀ p ∈ ann.source, p ∈ range f ↔ (ann p).2.2 = 0)
    (Z : Set N) (avoid : Disjoint Z (ann.symm '' block))
    (s : S) (base : f s ∈ Z)

variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] 
    [SecondCountableTopology S] [SecondCountableTopology N]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (o : OrientedAtlas 3 N)
    (hz : IsClosed Z) (b : ℕ → Cylinder → N) (bands : ∀ n, NeatBand (b n) (range f))
    (away : ∀ n, Disjoint (b n '' strip) Z)
    (rim : ∀ n, ∀ p ∈ b n '' strip ∩ range f, p ∈ ann.source ∧ (ann p).2 = 0)
    (t : ℕ → FundamentalGroup N (f s)) (core : ∀ n, basedCore (b n) f s (t n))
    (nontriv : ∀ n, t n ∉ baseGroup f s)
    (distinct : Function.Injective fun n => label (baseGroup f s) (t n))

include hb sm si levelSet avoid base o hz bands away rim core nontriv distinct in
theorem common_family (C : SubgroupCover (zero f s) (baseGroup (zero f) s)) :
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
  choose b' neat' away' rim' core' using fun n =>
    displace ann hb sm si levelSet Z avoid s base ef.isEmbedding (b n) (bands n) (away n)
      (rim n) (t n) (core n) n
  have sc : ∀ p ∈ ann.source, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ × ℝ) ∞ (fun q => (ann q).2) p :=
    fun p hp => (show ContMDiff mc 𝓘(ℝ,Plane) ∞ (Prod.snd : Model → Plane) from contMDiff_snd).contMDiffAt.comp p
      (sm.contMDiffAt (ann.open_source.mem_nhds hp))
  exact realized ef o ann (box_sub.trans hb) sc Z hz
    (avoid.mono_right (image_mono box_sub)) b' neat' away' rim' s t core' nontriv distinct C

end SurfaceConcordance.GraphBuild.Separation


