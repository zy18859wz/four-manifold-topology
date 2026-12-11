import SurfaceConcordance.EightIntrinsicMiddle
import SurfaceConcordance.EightIntrinsicValue
/-! Lemma 4.1 from the set equalities in a collar, with arbitrary band
access. A lift of the entire local patch detects the nontrivial coset. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
variable {S X W : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
    {f : C(S,X)} {i : C(X,W)} {s : S} {x : W} {a : Path x (i (f s))}
    {K : Set X} {t : FundamentalGroup W x}

theorem core_through (z : S) (η : Path s z) {w : W}
    (r : Path (i (f z)) w) (c : Path w w)
    (rad : ∀ u,r u ∈ i '' K) (lap : ∀ u,c u ∈ i '' K)
    (eq : let k := (a.trans (η.map (i.comp f).continuous)).trans r
          t = basedLoop (k.trans c) k) :
    Through i f s a K t := by
  refine ⟨z,η,r.trans (c.trans r.symm),?_,?_⟩
  · intro v
    rw [Path.trans_apply]
    split
    · exact rad _
    rw [Path.trans_apply]
    split
    · exact lap _
    exact rad _
  · let k := a.trans (η.map (i.comp f).continuous)
    refine eq.trans ?_
    apply End.ext
    let A := FundamentalGroupoid.fromPath ⟦k⟧
    let R := FundamentalGroupoid.fromPath ⟦r⟧
    let C := FundamentalGroupoid.fromPath ⟦c⟧
    change ((A ≫ R) ≫ C) ≫ inv (A ≫ R) =
      (A ≫ R ≫ C ≫ FundamentalGroupoid.fromPath ⟦r.symm⟧) ≫ inv A
    have er : FundamentalGroupoid.fromPath ⟦r.symm⟧ = inv R := by
      rw [← Groupoid.inv_eq_inv]
      rfl
    simp only [er,IsIso.inv_comp,Category.assoc]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [CompactSpace S]
    [T2Space S] [T2Space X] [T2Space W] [SecondCountableTopology S] [SecondCountableTopology X]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
    [ChartedSpace H W] [ConnectedSpace W] [ConnectedSpace S]

/-- Any smooth embedded Möbius band in the three-dimensional middle,
subject to precisely the two stated collar set equations and the
boundary intersection equation. Any access through the band is allowed. -/
theorem lemma41 (i : C(X,W)) (hi : IsOpenEmbedding i)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (e : C(M × ℝ,X)) (loc : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ e)
    (inj : Function.Injective e) (o : OrientedAtlas 3 M)
    (A : C(Klein.Mobius,M)) (emb : Embedded A)
    (cut : A ⁻¹' trace e f = range Klein.rim) (collars : Collars (trace e f) A)
    (s : S) {x : W} (a : Path x (i (f s)))
    (t : FundamentalGroup W x) (access : Through i f s a (range (band e A)) t)
    (nontriv : t ∉ surfaceImage (i.comp f) s a)
    (O : Set X) (op : IsOpen O) (sub : range (band e A) ⊆ O) :
    ∃ (g : C(S,X)) (A : Track f g) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
      (reg : Generic A) (D : Coordinate (surfaceImage (i.comp f) s a)),
      D.val = label _ t ∧
      (∀ z, (A.map z).2 = z.2) ∧
      ContMDiff (cyl 2) (𝓡 4) ∞ (fun z => (A.map z).1) ∧
      (∀ r : I, IsImmersion (𝓡 2) (𝓡 4) ∞ (fun y => (A.map (y,r)).1)) ∧
      (∀ r : I, r ≠ Patch.middle →
        IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun y => (A.map (y,r)).1)) ∧
      (∃ K : Set S, IsCompact K ∧ MapsTo f K O ∧
        (∀ y ∈ K, ∀ r, (A.map (y,r)).1 ∈ O) ∧
        ∀ y ∉ K, ∀ r, (A.map (y,r)).1 = f y) ∧
      (∃ u : UnitAddCircle ≃ₜ OrderedDouble A.map, ∀ θ, u (θ+half) = (u θ).swap) ∧
      Nonempty (UnorderedDouble A.map ≃ₜ UnitAddCircle) ∧
      totalCrossings A = 1 ∧
      qInAmbient i hi.injective J A s a ef.isEmbedding.injective eg.isEmbedding.injective reg =
        Finsupp.single D 1 := by
  let : Nonempty M := ⟨A (Klein.rim 0)⟩
  obtain ⟨d⟩ := product e loc inj
  have h := neat emb cut collars
  have near := (middle cut collars loc).near ef
  obtain ⟨B,hB⟩ := h.adapt o d near ef op (by rw [entire]; exact sub)
  have wider : Through i f s a (range B.P) t := access.mono (contains hB h)
  let c := (B.smooth hB.smooth ef.contMDiff).continuous
  have eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (B.finalMap c) :=
    B.embedding hB.smooth ef (t:=1) (by
      intro he
      have a : (1:ℝ) = 1/2 := congrArg Subtype.val he
      norm_num at a)
  obtain ⟨D,eq,val⟩ := through_value i hi ef s a t wider nontriv J hB.smooth
  refine ⟨B.finalMap c,B.track c,eg,B.generic hB.smooth ef,D,eq,fun _ => rfl,
    B.smooth hB.smooth ef.contMDiff,B.immersion hB.smooth ef,
    fun _ ht => B.embedding hB.smooth ef ht,⟨B.active,B.active_compact,?_,?_,
      fun y hy r => B.stationary y r hy⟩,
    ⟨B.ordered c ef.isEmbedding.injective,B.swap c ef.isEmbedding.injective⟩,
    ⟨B.unordered c ef.isEmbedding.injective⟩,B.total c ef.isEmbedding.injective,val⟩
  · rintro _ ⟨y,_,rfl⟩
    rw [B.initial]
    exact hB.small _
  · rintro _ ⟨y,_,rfl⟩ r
    change B.move (B.j y,r) ∈ O
    rw [B.on_patch]
    exact hB.small _


end SurfaceConcordance.Band.Intrinsic
