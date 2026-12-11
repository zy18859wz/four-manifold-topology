import SurfaceConcordance.ContinuousVanishing
import SurfaceConcordance.IntervalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! The necessary implication of Theorem 1.1 for a prescribed parametrized
homotopy, and the thin-interval assertion for any such deformation. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
abbrev raisedModel := (𝓡 4).prod 𝓘(ℝ)

/-- The first parameter deforms the prescribed homotopy. The second is its
original time. The top slice is smooth jointly with the surface coordinate
and is a smooth embedding at each time. -/
structure ProductDeformation (H : f.Homotopy g) where
  family : C(I × I × S,X × ℝ)
  initial : ∀ t z, family (0,t,z) = (H (t,z),0)
  atBottom : ∀ r z, family (r,0,z) = (f z,0)
  atTop : ∀ r z, family (r,1,z) = (g z,0)
  smoothFinish : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) raisedModel ∞ (fun z : I × S => family (1,z))
  embeddings : ∀ t, IsSmoothEmbedding (𝓡 2) raisedModel ∞ (fun z => family (1,t,z))

def prescribedTrack (H : f.Homotopy g) : Track f g :=
  Track.ofLiftedHomotopy (.id X) (F:=f) (G:=g) rfl rfl H

namespace ProductDeformation
variable {H : f.Homotopy g} (D : ProductDeformation H)
def slicePath (r : I) : f.Homotopy g where
  toFun z := (D.family (r,z)).1
  continuous_toFun := continuous_fst.comp (D.family.continuous.comp (continuous_const.prodMk continuous_id))
  map_zero_left z := congrArg Prod.fst (D.atBottom r z)
  map_one_left z := congrArg Prod.fst (D.atTop r z)

theorem relEnds : RelEnds (prescribedTrack H) (prescribedTrack (D.slicePath 1)) := by
  refine ⟨fun r => prescribedTrack (D.slicePath r),?_,?_,rfl⟩
  · exact ((continuous_fst.comp D.family.continuous).comp (continuous_fst.prodMk
      (((Track.collarTime_continuous.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)
  · apply congrArg prescribedTrack
    exact DFunLike.ext _ _ fun z => congrArg Prod.fst (D.initial z.1 z.2)

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
include D in
theorem confined [CompactSpace S] (U : Set ℝ) (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ D' : ProductDeformation H, ∀ r t z, (D'.family (r,t,z)).2 ∈ U := by
  obtain ⟨d,fix,_,inU⟩ := confine_compact_family (𝓡 4) D.family U hU
  refine ⟨⟨(⟨_,d.toHomeomorph.continuous⟩ : C(X × ℝ,X × ℝ)).comp D.family,?_,?_,?_,d.contMDiff.comp D.smoothFinish,?_⟩,
    fun r t z => inU (r,t,z)⟩
  · intro t z; change d (D.family (0,t,z)) = _; rw [D.initial,fix]
  · intro r z; change d (D.family (r,0,z)) = _; rw [D.atBottom,fix]
  · intro r z; change d (D.family (r,1,z)) = _; rw [D.atTop,fix]
  · intro t
    exact ⟨(D.embeddings t).isImmersion.comp_diffeomorph d,
      d.toHomeomorph.isEmbedding.comp (D.embeddings t).isEmbedding⟩
end ProductDeformation

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]
    [SecondCountableTopology S] [SecondCountableTopology X]
/-- Theorem 1.1, (2) implies (1). The initial homotopy can be continuous.
A single common interval reparametrization puts all tracks in product collars.
Orientations and compactness of X are unnecessary in this direction. -/
theorem q_zero_of_product_isotopy (H : f.Homotopy g)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (base : S) {x : X} (b : Path x (f base)) (h : Nonempty (ProductDeformation H)) :
    continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b = 0 := by
  obtain ⟨D⟩ := h
  rw [continuousQ_relEnds _ _ _ _ _ base b _ D.relEnds]
  let u : C(S × I,ℝ) := ⟨fun z => (D.family (1,Track.collarTime z.2,z.1)).2,
    (continuous_snd.comp D.family.continuous).comp
      (continuous_const.prodMk ((Track.collarTime_continuous.comp continuous_snd).prodMk continuous_fst))⟩
  apply continuousQ_zero_real _ _ _ _ _ base b u
  rintro ⟨z,t⟩ ⟨w,s⟩ e
  have ts : t = s := congrArg (fun a : (X × I) × ℝ => a.1.2) e
  subst s
  refine Prod.ext ?_ rfl
  apply (D.embeddings (Track.collarTime t)).isEmbedding.injective
  exact Prod.ext (congrArg (fun a : (X × I) × ℝ => a.1.1) e) (congrArg (fun a : (X × I) × ℝ => a.2) e)
end SurfaceConcordance.Geometric
