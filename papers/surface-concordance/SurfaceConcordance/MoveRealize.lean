import SurfaceConcordance.MoveMark

/-! The regular homotopy along an embedded Möbius band, with arbitrary
support control and the preferred based obstruction in the full ambient group. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

open Manifold

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {e : C(M × ℝ,X)} {b : Cylinder → M} {O : Set X}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [CompactSpace S] [T2Space W] {B : Patch f}
    (i : C(X,W)) (hi : Function.Injective i)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (s : S) {x : W} (a : Path x (i (f s)))
    (t : FundamentalGroup W x) (core : IsCore e b i f s a t)
    (nontriv : t ∉ surfaceImage (i.comp f) s a)

include core nontriv in
theorem Adapted.preferred_value [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (h : Adapted B e b O) (C : SubgroupCover x (surfaceImage (i.comp f) s a)) :
    ∃ D : Coordinate (surfaceImage (i.comp f) s a), D.val = label _ t ∧
      C.vectorEquiv (qLiftInAmbient i hi (B.track (B.smooth h.smooth ef.contMDiff).continuous)
        C.projection C.point C.covering (C.preferred (i.comp f) s a)
        (C.preferred_spec (i.comp f) s a).2.1 ef.isEmbedding.injective
        (B.final_injective h.smooth ef) (B.generic h.smooth ef)) = Finsupp.single D 1 := by
  apply single_transport
  rcases C with @⟨E,top,pc,p,hp,w,hw,im⟩
  subst x
  let C : SubgroupCover (p w) (surfaceImage (i.comp f) s a) := ⟨E,p,hp,w,rfl,im⟩
  let F := C.preferred (i.comp f) s a
  have hf : (p : E → W) ∘ F = i.comp f := (C.preferred_spec (i.comp f) s a).2.1
  have st : F s = (preferredPoint p hp w (i.comp f) s a).val :=
    (C.preferred_spec (i.comp f) s a).1
  have he : FundamentalGroup.mapOfEq p (rfl : p w = p w) = FundamentalGroup.map p w := by
    ext z
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  have same : pointedSubgroup p w = surfaceImage (i.comp f) s a := by
    rw [he] at im
    exact im
  let α := PathConnectedSpace.somePath w (F (B.site 0))
  have eq := (B.label_at_center i p hp F hf α).symm.trans
    (h.core_label i hi p hp w s a F hf st ef.isEmbedding.injective t core)
  have nt : B.basedCore i p hp F hf α ∉ pointedSubgroup p w := by
    intro bad
    apply nontriv
    rw [← same]
    exact (label_identity_iff _ _).mp (eq.symm.trans ((label_identity_iff _ _).mpr bad))
  exact ⟨B.coordinate i p hp F hf α nt,eq,B.value i hi p hp F hf α nt h.smooth ef⟩

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
    [ChartedSpace H W] [ConnectedSpace W] [ConnectedSpace S]

include core nontriv in
theorem Adapted.value (h : Adapted B e b O) :
    ∃ D : Coordinate (surfaceImage (i.comp f) s a), D.val = label _ t ∧
    qInAmbient i hi J (B.track (B.smooth h.smooth ef.contMDiff).continuous) s a
      ef.isEmbedding.injective (B.final_injective h.smooth ef) (B.generic h.smooth ef) =
      Finsupp.single D 1 := by
  let C := (chart_subgroupCover J x (surfaceImage (i.comp f) s a)).some
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact h.preferred_value i hi ef s a t core nontriv C

variable [SecondCountableTopology S] [SecondCountableTopology X]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M]

include core nontriv in
/-- Lemma 4.1. The target X may be the smooth interior of W and i its
inclusion. The proof needs no injectivity of the surface fundamental
group or essentiality of its boundary circle. The input loop is given
by the actual band, the chosen access, and a path on the initial surface.
Every genericity, regularity, and double-locus assertion is for the
same constructed track. -/
theorem lemma41 (o : OrientedAtlas 3 M) (d : Product e) (h : NeatBand b (trace e f))
    (near : NearMiddle e f b) (op : IsOpen O) (sub : locus e b ⊆ O) :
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
      qInAmbient i hi J A s a ef.isEmbedding.injective eg.isEmbedding.injective reg =
        Finsupp.single D 1 := by
  obtain ⟨B,hB⟩ := h.adapt o d near ef op sub
  let c := (B.smooth hB.smooth ef.contMDiff).continuous
  have eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (B.finalMap c) :=
    B.embedding hB.smooth ef (t:=1) (by
      intro he
      have a : (1:ℝ) = 1/2 := congrArg Subtype.val he
      norm_num at a)
  obtain ⟨D,eq,val⟩ := hB.value i hi ef s a t core nontriv J
  refine ⟨B.finalMap c,B.track c,eg,B.generic hB.smooth ef,D,eq,fun _ => rfl,
    B.smooth hB.smooth ef.contMDiff,B.immersion hB.smooth ef,
    fun _ ht => B.embedding hB.smooth ef ht,⟨B.active,B.active_compact,?_,?_,
      fun y hy r => B.stationary y r hy⟩,
    ⟨B.ordered c ef.isEmbedding.injective,B.swap c ef.isEmbedding.injective⟩,
    ⟨B.unordered c ef.isEmbedding.injective⟩,val⟩
  · rintro _ ⟨y,_,rfl⟩
    rw [B.initial]
    exact hB.small _
  · rintro _ ⟨y,_,rfl⟩ r
    change B.move (B.j y,r) ∈ O
    rw [B.on_patch]
    exact hB.small _

end SurfaceConcordance.Band
