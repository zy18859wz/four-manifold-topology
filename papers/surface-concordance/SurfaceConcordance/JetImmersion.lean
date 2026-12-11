import SurfaceConcordance.JetRank
import SurfaceConcordance.RaisedChartIdentity

/-! Apply the rank theorem only at interior points. On the boundary,
the given collars provide actual product immersion charts. -/
noncomputable section
namespace SurfaceConcordance.Jet
open Geometric Manifold Set Topology Filter
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    {C : Set I} {b : S × I → X × ℝ}

theorem boundary_graph (sm : ContMDiff (cyl 2) raisedModel ∞ b)
    (fixed : ∀ t ∈ C, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,t)).1))
    (z : S × I) (hz : z.2 ∈ C)
    (collar : ∀ᶠ t in 𝓝 z.2, ∀ x, b (x,t) = b (x,z.2)) :
    IsImmersionAtOfComplement (Euc 3) (cyl 2) raisedTrackModel ∞ (graph b) z := by
  let slice : S → X × ℝ := fun x => b (x,z.2)
  have ss : ContMDiff (𝓡 2) raisedModel ∞ slice :=
    sm.comp (contMDiff_id.prodMk contMDiff_const)
  have is := External.interior_rank (𝓡 2) raisedModel (Euc 3)
    (by simp [Euc,Module.finrank_prod]) slice z.1
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall ss) (frozen_injective (z:=z) sm (fixed _ hz))
  have ii : IsImmersionOfComplement PUnit.{1} (𝓡∂ 1) (𝓡∂ 1) ∞ (@id I) :=
    IsImmersionOfComplement.id
  have ip := is.prodMap (ii z.2)
  apply (ip.trans_F (ContinuousLinearEquiv.prodUnique ..)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.continuousAt (x:=z)).eventually collar] with r hr
  exact Prod.ext (hr r.1).symm rfl

theorem immersion (sm : ContMDiff (cyl 2) raisedModel ∞ b)
    (fixed : ∀ t ∈ C, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,t)).1))
    (full : RegularOff (𝓡 2) raisedModel C b)
    (lo : 0 ∈ C) (hi : 1 ∈ C)
    (bottom : ∀ᶠ t in 𝓝 (0:I), ∀ x, b (x,t) = b (x,0))
    (top : ∀ᶠ t in 𝓝 (1:I), ∀ x, b (x,t) = b (x,1)) :
    IsImmersion (cyl 2) raisedTrackModel ∞ (graph b) := by
  apply IsImmersionOfComplement.isImmersion (F:=Euc 3)
  intro z
  by_cases hz : z.2 = 0
  · exact boundary_graph sm fixed z (hz ▸ lo) (by rw [hz]; exact bottom)
  by_cases hu : z.2 = 1
  · exact boundary_graph sm fixed z (hu ▸ hi) (by rw [hu]; exact top)
  have h : 0 < z.2 ∧ z.2 < 1 :=
    ⟨lt_of_le_of_ne bot_le (Ne.symm hz),lt_of_le_of_ne le_top hu⟩
  apply External.interior_rank (cyl 2) raisedTrackModel (Euc 3)
    (by simp [Euc,Module.finrank_prod]) (graph b) z (cylInterior _ h) ?_
    (Eventually.of_forall (sm.prodMk contMDiff_snd))
  · apply graph_injective sm
    by_cases c : z.2 ∈ C
    · exact frozen_injective sm (fixed _ c)
    · exact free_injective full z c
  · change graph b z ∈ raisedTrackModel.interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,Icc_isInteriorPoint_interior h⟩

end SurfaceConcordance.Jet
