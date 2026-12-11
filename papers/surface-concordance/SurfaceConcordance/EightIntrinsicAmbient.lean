import SurfaceConcordance.EightIntrinsic

/-! The ambient statement, including a possible boundary, arbitrary
access on the surface and within the band, and any prescribed
neighbourhood in W of the given embedded band. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open SmoothInterior
variable {S W H M : Type*} [TopologicalSpace S] [TopologicalSpace W]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S] [ConnectedSpace S]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H W] [IsManifold J ∞ W]
    [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]

/-- Lemma 4.1 in the actual smooth interior. The path c may be either
orientation of the based core. In fact any loop in the band works
provided the resulting marked class is outside the surface subgroup. -/
theorem ambient41 (f : C(S,space J W))
    (ef : letI := euclidean J W
          IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (e : C(M × ℝ,space J W))
    (loc : letI := euclidean J W
           IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ e)
    (inj : Function.Injective e) (o : OrientedAtlas 3 M)
    (A : C(Klein.Mobius,M)) (emb : Embedded A)
    (cut : A ⁻¹' trace e f = range Klein.rim) (collars : Collars (trace e f) A)
    (s : S) {x : W} (a : Path x (f s).val) (z : S) (η : Path s z)
    {w : W} (r : Path (f z).val w) (c : Path w w)
    (rad : ∀ u, r u ∈ range ((SmoothInterior.inclusion J W).comp (band e A)))
    (lap : ∀ u, c u ∈ range ((SmoothInterior.inclusion J W).comp (band e A)))
    (t : FundamentalGroup W x)
    (eq : let k := (a.trans (η.map ((SmoothInterior.inclusion J W).comp f).continuous)).trans r
          t = basedLoop (k.trans c) k)
    (nontriv : t ∉ surfaceImage ((SmoothInterior.inclusion J W).comp f) s a)
    (O : Set W) (op : IsOpen O) (sub : range ((SmoothInterior.inclusion J W).comp (band e A)) ⊆ O) :
    letI := euclidean J W
    letI := manifold J W
    let i := SmoothInterior.inclusion J W
    ∃ (g : C(S,space J W)) (T : Track f g) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
      (reg : Generic T) (D : Coordinate (surfaceImage (i.comp f) s a)),
      D.val = label _ t ∧
      (∀ z, (T.map z).2 = z.2) ∧
      ContMDiff (cyl 2) (𝓡 4) ∞ (fun z => (T.map z).1) ∧
      (∀ r : I, IsImmersion (𝓡 2) (𝓡 4) ∞ (fun y => (T.map (y,r)).1)) ∧
      (∀ r : I, r ≠ Patch.middle →
        IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun y => (T.map (y,r)).1)) ∧
      (∃ K : Set S, IsCompact K ∧ MapsTo (i.comp f) K O ∧
        (∀ y ∈ K, ∀ r, (T.map (y,r)).1.val ∈ O) ∧
        ∀ y ∉ K, ∀ r, (T.map (y,r)).1 = f y) ∧
      (∃ u : UnitAddCircle ≃ₜ OrderedDouble T.map, ∀ θ, u (θ+half) = (u θ).swap) ∧
      Nonempty (UnorderedDouble T.map ≃ₜ UnitAddCircle) ∧
      totalCrossings T = 1 ∧
      qInAmbient i (openEmbedding J W).injective J T s a ef.isEmbedding.injective
        eg.isEmbedding.injective reg = Finsupp.single D 1 := by
  let := euclidean J W
  let := manifold J W
  let i := SmoothInterior.inclusion J W
  have inc : range (i.comp (band e A)) ⊆ i '' range (band e A) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,mem_range_self y,rfl⟩
  have thru : Through i f s a (range (band e A)) t :=
    core_through z η r c (fun u => inc (rad u)) (fun u => inc (lap u)) eq
  exact lemma41 J i (openEmbedding J W) ef e loc inj o A emb cut collars s a t thru
    nontriv (i ⁻¹' O) (op.preimage i.continuous) (by
      rintro _ ⟨y,rfl⟩
      exact sub (mem_range_self y))

end SurfaceConcordance.Band.Intrinsic
