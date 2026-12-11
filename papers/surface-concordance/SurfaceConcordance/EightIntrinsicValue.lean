import SurfaceConcordance.EightIntrinsicAccess

/-! Compute the prescribed obstruction from any nontrivial loop in the patch. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

open Manifold

variable {W : Type*} [TopologicalSpace W]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [CompactSpace S] [T2Space W] {B : Patch f}
    (i : C(X,W)) (hi : IsOpenEmbedding i)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (s : S) {x : W} (a : Path x (i (f s)))
    (t : FundamentalGroup W x) (access : Through i f s a (range B.P) t)
    (nontriv : t ∉ surfaceImage (i.comp f) s a)

include access nontriv in
theorem through_preferred [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (h : B.Smooth) (C : SubgroupCover x (surfaceImage (i.comp f) s a)) :
    ∃ D : Coordinate (surfaceImage (i.comp f) s a), D.val = label _ t ∧
      C.vectorEquiv (qLiftInAmbient i hi.injective (B.track (B.smooth h ef.contMDiff).continuous)
        C.projection C.point C.covering (C.preferred (i.comp f) s a)
        (C.preferred_spec (i.comp f) s a).2.1 ef.isEmbedding.injective
        (B.final_injective h ef) (B.generic h ef)) = Finsupp.single D 1 := by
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
    (access_label i hi p hp w s a F hf st h t access (by rwa [same]))
  have nt : B.basedCore i p hp F hf α ∉ pointedSubgroup p w := by
    intro bad
    apply nontriv
    rw [← same]
    exact (label_identity_iff _ _).mp (eq.symm.trans ((label_identity_iff _ _).mpr bad))
  exact ⟨B.coordinate i p hp F hf α nt,eq,B.value i hi.injective p hp F hf α nt h ef⟩

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
    [ChartedSpace H W] [ConnectedSpace W] [ConnectedSpace S]

include access nontriv in
theorem through_value (h : B.Smooth) :
    ∃ D : Coordinate (surfaceImage (i.comp f) s a), D.val = label _ t ∧
    qInAmbient i hi.injective J (B.track (B.smooth h ef.contMDiff).continuous) s a
      ef.isEmbedding.injective (B.final_injective h ef) (B.generic h ef) =
      Finsupp.single D 1 := by
  let C := (chart_subgroupCover J x (surfaceImage (i.comp f) s a)).some
  let := chart_locallyPathConnected (M:=S) (𝓡 2)
  let := chart_pathConnected (M:=S) (𝓡 2)
  exact through_preferred i hi ef s a t access nontriv h C


end SurfaceConcordance.Band.Intrinsic
