import SurfaceConcordance.BandSixLabels

/-! Construct the four-dimensional data and family from neat spatial
bands. No four-dimensional charts, moves, collars, or labels as hypotheses. -/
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
variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space S] [T2Space N] [SecondCountableTopology S] [SecondCountableTopology N]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    {f : C(S,N)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (o : OrientedAtlas 3 N)
    (ann : OpenPartialHomeomorph N Model) (hb : box ⊆ ann.target)
    (hs : ∀ p ∈ ann.source, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ × ℝ) ∞ (fun q => (ann q).2) p)
    (Z : Set N) (hz : IsClosed Z) (avoid : Disjoint Z (ann.symm '' box))
    (b : ℕ → Cylinder → N) (bands : ∀ n, NeatBand (b n) (range f))
    (away : ∀ n, Disjoint (b n '' strip) Z)
    (rim : ∀ n, b n '' strip ∩ range f ⊆ plateau ann n)
    (s : S) (t : ℕ → FundamentalGroup N (f s)) (core : ∀ n, basedCore (b n) f s (t n))
    (nontriv : ∀ n, t n ∉ baseGroup f s)
    (distinct : Function.Injective fun n => label (baseGroup f s) (t n))

include o hb hs hz avoid bands away rim core nontriv distinct in
theorem realized (C : SubgroupCover (zero f s) (baseGroup (zero f) s)) :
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
  intro ε i a
  obtain ⟨H,sh,_,_,flatH,_,O,apart,U⟩ :=
    separate ann hb hs (range f) Z (isCompact_range f.continuous).isClosed hz avoid
      (fun n => b n '' strip) away rim
  have sub n : locus (tube H n) (b n) ⊆ O n := by
    rw [tube_locus]
    exact (U n).2.1
  have dis : Pairwise fun j k => Disjoint (O (idx j)) (O (idx k)) :=
    fun _ _ ne => apart (idx_inj.ne ne)
  have protectedSet (n : ℕ+) : Disjoint (zero f '' (f ⁻¹' Z)) (O (idx n)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hp
    exact ((U _).2.2.1 hp).1 hx
  have inj : Function.Injective fun n => label (baseGroup (zero f) s) (up f s (t (idx n))) :=
    fun _ _ eq => idx_inj (distinct (up_reflect f s eq))
  obtain ⟨B,d,sm,D,adapt,labels,rest⟩ := coherent_family ε i Function.injective_id
    (fun n => tube H (idx n)) (fun n => b (idx n)) (fun n => O (idx n)) s a C
    (fun n => up f s (t (idx n)))
    (fun n => core_zero H _ (core _) (fun p h => flatH _ p (rim _ h)))
    (fun n => up_out f s (nontriv _)) o (fun n => (smooth_product _ _ sh).some)
    (fun n => neat (plateau_open ann _) (flatH _) (rim _) (bands _))
    (fun n => collar_of_near ε (near (plateau_open ann _) (flatH _) (rim _)))
    (fun n => (U _).1) (fun n => sub _) dis inj (f ⁻¹' Z) protectedSet
  refine ⟨B,d,sm,D,?_,labels,?_,rest⟩
  · rintro n _ ⟨y,rfl⟩
    exact (U _).2.2.1 ((adapt n).small y)
  · intro n
    exact ⟨_,_,_,adapt n,core_zero H _ (core _) (fun p h => flatH _ p (rim _ h))⟩

end SurfaceConcordance.GraphBuild.Separation

