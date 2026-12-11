import SurfaceConcordance.Theorem61

/-! Proposition 2.10 in the form needed for the ambient four-manifold.
The chosen terminal map is in the full cover, and may differ from the
initial lift. There is no marking assumption on intermediate slices. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Topology Set SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f g : C(S,space J W)} {v : S} {w : W} (hw : w ∈ J.interior W) {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
  (ef : InteriorEmbedding J f) (eg : InteriorEmbedding J g)

theorem ambient_return_iff (a : ObstructionVector (surfaceImage ((inclusion J W).comp f) v b)) :
    a ∈ indeterminacyInAmbient J hw C ef ↔
    ∃ L : Track f f, (EndMark.loopMark ((inclusion J W).comp f) v b C).IsMarked (L.intoAmbient (inclusion J W)) ∧
      ambientMarkedValue J C ef ef L = a := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  have h := Interior.range_iff (collar J f) C.projection C.covering C.point (C.over.symm ▸ hw)
    _ (C.preferred_spec ((inclusion J W).comp f) v b).2.1 ef
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨A,ha,eq⟩ := (h (Interior.ambientTheta (collar J f) C.projection C.covering C.point (C.over.symm ▸ hw)
      _ (C.preferred_spec ((inclusion J W).comp f) v b).2.1 ef k)).mp ⟨k,rfl⟩
    exact ⟨A,ha,congrArg C.vectorEquiv eq⟩
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨k,eq⟩ := (h _).mpr ⟨A,ha,rfl⟩
    exact ⟨k,congrArg C.vectorEquiv eq⟩

theorem ambient_flip {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    {a b : C(A,B)} (i : C(B,X)) (L : Track a b) :
    L.reversed.intoAmbient i = (L.intoAmbient i).reversed := by
  apply (show ∀ M N : Track (i.comp b) (i.comp a), (∀ z, M.map z = N.map z) → M = N from by
    rintro ⟨h,_,_,_⟩ ⟨k,_,_,_⟩ e
    exact Track.mk.injEq _ _ _ _ _ _ _ _ |>.mpr (ContinuousMap.ext e))
  intro z
  exact Prod.ext rfl rfl

theorem ambient_difference (m : EndMark ((inclusion J W).comp f) ((inclusion J W).comp g) v b C)
    (A B : Track f g) (ha : m.IsMarked (A.intoAmbient (inclusion J W)))
    (hb : m.IsMarked (B.intoAmbient (inclusion J W))) :
    ambientMarkedValue J C ef eg A + ambientMarkedValue J C ef eg B ∈
      indeterminacyInAmbient J hw C ef := by
  letI := euclidean J W
  letI := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let i := inclusion J W
  let hi := (openEmbedding J W).isEmbedding
  let p := C.projection
  let hp := C.covering
  let F := C.preferred (i.comp f) v b
  let hf := (C.preferred_spec (i.comp f) v b).2.1
  let fi := ef.isEmbedding.injective
  let gi := eg.isEmbedding.injective
  let sf := ef.contMDiff
  let sg := eg.contMDiff
  apply (ambient_return_iff J hw C ef _).mpr
  refine ⟨Concat.concat A B.reversed,?_,?_⟩
  · rw [ambient_concat i,ambient_flip i B]
    exact m.loop_of_marked ha hb
  · unfold ambientMarkedValue
    rw [continuousQLiftInAmbient_concat i hi A B.reversed p C.point hp F m.terminal hf m.projects
      fi gi fi sf sg sf ha,continuousQLiftInAmbient_reversed i hi B p C.point hp F m.terminal
      hf m.projects fi gi sf sg hb,map_add]

theorem sphereHom_zero (o : InteriorOrientation J W) {H : Subgroup (FundamentalGroup W w)}
    (d : Coordinate H) (no : ∀ a, label H a = d.val → orderOf a ≠ 2) (α : PiThree W w) :
    sphereHom J hw o H α d = 0 := by
  letI := euclidean J W
  letI := manifold J W
  letI := interiorConnected (W:=W) J
  exact Sphere.transfer_zero H d no (Interior.ambientMu o (interiorEquivalence J) hw α)

end SurfaceConcordance.Geometric
