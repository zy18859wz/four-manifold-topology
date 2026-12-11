import SurfaceConcordance.StraightenLevel

/-! Smooth lifting of a parametrized isotopy in X × ℝ/ℤ. Local real
representatives and the homotopy lift differ by a locally constant
translation. All immersion and embedding claims are about the maps
themselves, including times zero and one. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Topology Filter
open scoped Manifold ContDiff

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 4) ∞ X]

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S] [SecondCountableTopology X]

/-- Every continuous real lift of the straightened circle-valued isotopy
is a jointly smooth isotopy in the sense used by ProductDeformation. -/
theorem smooth_lifted_isotopy [CompactSpace S] [T2Space X]
    (F : C(I × S,X × AddCircle (1:ℝ))) (emb : IsCircleEmbedding (circleLevel F))
    (h : C(I × S,ℝ))
    (lifts : ∀ u, (h u : AddCircle (1:ℝ)) = (F u).2) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 2)) raisedModel ∞ (fun y => ((F y).1,h y)) ∧
    ∀ t : I, IsSmoothEmbedding (𝓡 2) raisedModel ∞ (fun z => ((F (t,z)).1,h (t,z))) := by
  obtain ⟨smooth,slices⟩ := lifted_level_immersion F emb.2 h lifts
  refine ⟨smooth,fun t => ⟨slices t,?_⟩⟩
  · have cont := (F.continuous.fst.prodMk h.continuous).comp
      (continuous_const (y:=t) |>.prodMk (continuous_id (X:=S)))
    refine (cont.isClosedEmbedding ?_).isEmbedding
    intro z w he
    have he' : F (t,z) = F (t,w) := Prod.ext (congrArg (fun a : X × ℝ => a.1) he)
      ((lifts _).symm.trans ((congrArg (fun r : ℝ => (r : AddCircle (1:ℝ))) (congrArg Prod.snd he)).trans (lifts _)))
    exact congrArg Prod.fst (emb.1.injective (a₁:=(z,t)) (a₂:=(w,t)) (Prod.ext he' rfl))
end SurfaceConcordance.Geometric
