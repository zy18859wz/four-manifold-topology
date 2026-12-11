import SurfaceConcordance.ImageCircles

/-! The parity vector for the actual ambient cover bounds the full count.
The circle count is unchanged by the inclusion of the spatial interior. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem SubgroupCover.transport_card {W : Type*} [TopologicalSpace W] {w : W}
    {H : Subgroup (FundamentalGroup W w)} (C : SubgroupCover w H)
    (a : ObstructionVector (pointedSubgroup C.projection C.point)) :
    (C.vectorEquiv a).support.card = a.support.card := by
  rcases C with @⟨E,top,pc,p,hp,x,hw,im⟩
  subst w
  have e : FundamentalGroup.mapOfEq p (rfl : p x = p x) = FundamentalGroup.map p x := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  simp only [SubgroupCover.vectorEquiv]
  have h : pointedSubgroup p x = H := (congrArg MonoidHom.range e).symm.trans im
  cases h
  rfl

namespace Geometric
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f g k : C(S,space J W)} {v : S} {w : W} {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
  (ef : InteriorEmbedding J f) (eg : InteriorEmbedding J g)

theorem total_ambient (A : Track f g) :
    totalCrossings (A.intoAmbient (inclusion J W)) = totalCrossings A :=
  (ENat.card_congr ((Interior.incidences A).allEquiv
    (orderedIntoAmbient (inclusion J W) (openEmbedding J W).injective A).surjective)).symm

theorem support_le_total (A : Track f g) (reg : InteriorGeneric J A) :
    ((ambientMarkedValue J C ef eg A).support.card : ℕ∞) ≤ totalCrossings A := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let i := inclusion J W
  let hp := C.covering
  let p := C.projection
  let F := C.preferred (i.comp f) v b
  let hf := (C.preferred_spec (i.comp f) v b).2.1
  let T := A.intoAmbient i
  let L := T.liftFrom p hp F hf
  let hL := T.liftFrom_projects p hp F hf
  let _ := covered_hausdorff hp
  let _ := ambient_different_lc i (openEmbedding J W).injective A L ef.isEmbedding.injective
    eg.isEmbedding.injective reg
  let _ := SpatialCount.finite_crossed p C.point T.map L hL hp
  let d := SpatialCount.mapLabel p C.point T.map L hL
  have le := card_coordinates_le_total d (genericVector d).support
    (fun _ h => Finsupp.mem_support_iff.mp h)
  unfold ambientMarkedValue
  rw [SubgroupCover.transport_card,continuousQLiftInAmbient_eq i (openEmbedding J W).isEmbedding
    A p C.point hp F hf ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff eg.contMDiff
    A (RelEnds.refl _) reg,← total_ambient J A]
  exact le

theorem ambient_append_embedded (A : Track f g) (B : Track g k) (ek : InteriorEmbedding J k)
    (emb : Function.Injective B.map) :
    ambientMarkedValue J C ef ek (Concat.concat A B) = ambientMarkedValue J C ef eg A := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let i := inclusion J W
  let hi := (openEmbedding J W).isEmbedding
  let p := C.projection
  let hp := C.covering
  let F := C.preferred (i.comp f) v b
  let hf := (C.preferred_spec (i.comp f) v b).2.1
  let G := (A.intoAmbient i).terminalLift p hp F hf
  let hg := (A.intoAmbient i).terminalLift_projects p hp F hf
  have zero := continuousQLiftInAmbient_zero_real i hi B p C.point hp G hg eg.isEmbedding.injective
    ek.isEmbedding.injective eg.contMDiff ek.contMDiff (.const _ 0)
    (fun _ _ h => emb (congrArg Prod.fst h))
  unfold ambientMarkedValue
  rw [continuousQLiftInAmbient_concat i hi A B p C.point hp F G hf hg ef.isEmbedding.injective
    eg.isEmbedding.injective ek.isEmbedding.injective ef.contMDiff eg.contMDiff ek.contMDiff rfl,
    zero,add_zero]


/-- The intermediate endpoint only has to be smooth and injective. The
appended piece may be a purely continuous embedded track. -/
theorem support_after_append (A : Track f k) (B : Track k g) (reg : InteriorGeneric J A)
    (ki : Function.Injective k)
    (sk : letI := euclidean J W
          ContMDiff (𝓡 2) (𝓡 4) ∞ k)
    (emb : Function.Injective B.map) :
    ((ambientMarkedValue J C ef eg (Concat.concat A B)).support.card : ℕ∞) ≤ totalCrossings A := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let i := inclusion J W
  let hi := (openEmbedding J W).isEmbedding
  let p := C.projection
  let hp := C.covering
  let F := C.preferred (i.comp f) v b
  let hf := (C.preferred_spec (i.comp f) v b).2.1
  let T := A.intoAmbient i
  let G := T.terminalLift p hp F hf
  let hg := T.terminalLift_projects p hp F hf
  let L := T.liftFrom p hp F hf
  let hL := T.liftFrom_projects p hp F hf
  let _ := covered_hausdorff hp
  let _ := ambient_different_lc i hi.injective A L ef.isEmbedding.injective ki reg
  let _ := SpatialCount.finite_crossed p C.point T.map L hL hp
  let d := SpatialCount.mapLabel p C.point T.map L hL
  have le := card_coordinates_le_total d (genericVector d).support
    (fun _ h => Finsupp.mem_support_iff.mp h)
  have zero := continuousQLiftInAmbient_zero_real i hi B p C.point hp G hg ki
    eg.isEmbedding.injective sk eg.contMDiff (.const _ 0) (fun _ _ h => emb (congrArg Prod.fst h))
  unfold ambientMarkedValue
  rw [SubgroupCover.transport_card,continuousQLiftInAmbient_concat i hi A B p C.point hp F G hf hg
    ef.isEmbedding.injective ki eg.isEmbedding.injective ef.contMDiff sk eg.contMDiff rfl,
    zero,add_zero, continuousQLiftInAmbient_eq i hi A p C.point hp F hf ef.isEmbedding.injective ki
    ef.contMDiff sk A (RelEnds.refl _) reg,← total_ambient J A]
  exact le

end Geometric
end SurfaceConcordance
