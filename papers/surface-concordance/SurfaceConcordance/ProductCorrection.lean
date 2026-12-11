import SurfaceConcordance.NormalizerAction

/-! The two embedded corrections for Y, with no condition on a competitor's
time coordinate. The existence of loops representing the extra factor is a
separate geometric question for a punctured old summand. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
section
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {a b c d : C(S,X)} (A : Track a b) (B : Track b c) (L : Track c d)
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (F : C(S,E)) (hf : (p : E → X) ∘ F = a)
open Concat
theorem terminal_assoc :
    (concat A (concat B L)).terminalLift p hp F hf =
      (concat (concat A B) L).terminalLift p hp F hf := by
  let G := A.terminalLift p hp F hf
  let hg := A.terminalLift_projects p hp F hf
  let hK := B.terminalLift_projects p hp G hg
  rw [Track.terminalLift_concat p hp hf hg A _ rfl,
    Track.terminalLift_concat p hp hg hK B L rfl,
    Track.terminalLift_concat p hp hf hK (concat A B) L
      (Track.terminalLift_concat p hp hf hg A B rfl)]
end
variable {S X W G K : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
    [Group G] [Group K] (i : C(X,W)) {f g : C(S,X)} (v : S)
    (H : Subgroup G) (j : G × K →* FundamentalGroup W ((i.comp g) v))
    (surface : (FundamentalGroup.map (i.comp g) v).range = (H.prod (⊥ : Subgroup K)).map j)
    (norm : Subgroup.normalizer ((FundamentalGroup.map (i.comp g) v).range : Set _) =
      (H.prod (⊤ : Subgroup K)).map j)
    (rotations : ∀ a : K, ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient i) = j (1,a))

variable [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S] {n : ℕ}
    (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map (i.comp g) v))
    {w : W} {b : Path w (i (f v))}
    (C : SubgroupCover w (surfaceImage (i.comp f) v b)) (m : EndMark (i.comp f) (i.comp g) v b C)
    (T : Track f g) (mark : m.IsMarked (T.intoAmbient i)) (gi : Function.Injective g)

include surface norm hn genus pi rotations mark gi in
theorem product_correction (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))) :
    ∃ B : Track (g.comp (homeoMap φ)) g, Function.Injective B.map ∧
      m.IsMarked ((Concat.concat A B).intoAmbient i) ∧
      totalCrossings (Concat.concat A B) = totalCrossings A ∧
      (Function.Injective A.map → Function.Injective (Concat.concat A B).map) := by
  obtain ⟨U,hu⟩ := terminal_isotopy i v H j surface norm hn genus pi T φ A
  let R := reparametrizeTop g φ U
  have ri := reparametrize_injective g gi φ U hu
  obtain ⟨L,li,hl⟩ := kill_extra_trace i v H j surface norm rotations T (Concat.concat A R)
  have bi := Concat.injective_concat R L gi ri li
  have si := gi.comp φ.injective
  refine ⟨Concat.concat R L,bi,?_,total_append A _ si bi,fun h => Concat.injective_concat A _ si h bi⟩
  let p := C.projection
  let hp := C.covering
  let F := C.preferred (i.comp f) v b
  let hf := (C.preferred_spec (i.comp f) v b).2.1
  have eq := terminal_after_loop v (T.intoAmbient i) ((Concat.concat A R).intoAmbient i)
    p hp F hf (L.intoAmbient i) hl
  rw [ambient_concat] at eq
  apply Eq.trans _ (eq.trans mark)
  rw [ambient_concat,ambient_concat]
  exact terminal_assoc (A.intoAmbient i) (R.intoAmbient i) (L.intoAmbient i) p hp F hf

end Geometric
end SurfaceConcordance
