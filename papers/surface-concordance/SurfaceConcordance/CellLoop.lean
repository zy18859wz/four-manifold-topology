import SurfaceConcordance.Theorem61

/-! The loop used in Theorem 6.1 is in the original marked relative
class, even if the input loop visits the spatial boundary. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Geometric Set
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
    {U : Set W} {f : C(S,U)} (D : Push U (range ((incl U).comp f)))
    (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = (incl U).comp f) [T2Space S] [CompactSpace S]

theorem pushed_relative (γ : Path F F) :
    RelEnds (loopTrack p F hf γ) ((pushedTrack D p hp F hf γ).intoAmbient (incl U)) := by
  let H := D.lift p hp
  let L (z : I × I) : C(S,E) := ⟨fun s => H.h (z.1,γ z.2 s),
    H.h.continuous.comp (continuous_const.prodMk (γ z.2).continuous)⟩
  have ct : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact H.h.continuous.comp (continuous_fst.fst.prodMk
      (continuous_eval.comp ((γ.continuous.comp continuous_fst.snd).prodMk continuous_snd)))
  have fixed (t r : I) (e : γ r = F) : L (t,r) = F := by
    apply ContinuousMap.ext
    intro s
    change H.h (t,γ r s) = _
    rw [e]
    exact H.fix t _ (based_fixed p F hf s)
  let δ : Path F F :=
    ⟨⟨fun r => L (1,r),ct.comp (continuous_const.prodMk continuous_id)⟩,
      fixed _ _ γ.source,fixed _ _ γ.target⟩
  have rel : γ.Homotopic δ := by
    refine ⟨⟨⟨⟨L,ct⟩,fun r => ContinuousMap.ext fun s => H.start _,fun _ => rfl⟩,?_⟩⟩
    intro t r hr
    have er : γ r = F := by
      rcases hr with h|h
      · exact h.symm ▸ γ.source
      · exact (show r = 1 from h).symm ▸ γ.target
    exact (fixed t r er).trans er.symm
  exact loopTrack_relEnds p F hf rel

end SurfaceConcordance.Interior

namespace SurfaceConcordance.Geometric
open SmoothInterior
open scoped Manifold ContDiff
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [CompactSpace S] [T2Space S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f : C(S,space J W)} {v : S} {w : W} {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))

theorem loopRepresentative_relative (γ : Path (C.preferred ((inclusion J W).comp f) v b)
    (C.preferred ((inclusion J W).comp f) v b)) :
    RelEnds (loopTrack C.projection _ (C.preferred_spec ((inclusion J W).comp f) v b).2.1 γ)
      ((loopRepresentative J C γ).intoAmbient (inclusion J W)) :=
  Interior.pushed_relative (collar J f) C.projection C.covering _ _ γ

end SurfaceConcordance.Geometric
