import SurfaceConcordance.MoveLift
import SurfaceConcordance.MoveGeneric
import SurfaceConcordance.AmbientContinuous

/-! Count the actual double circle of the extended map with the actual
initial lift in a connected covering of the whole ambient manifold. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
open CircleCount
variable (B : Patch f) {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    [PathConnectedSpace E]
    (i : C(X,W)) (hi : Function.Injective i) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)
    {v : E} (α : Path v (F (B.site 0)))
    (nontriv : B.basedCore i p hp F hf α ∉ pointedSubgroup p v)

def corePts (x : UnitAddCircle) : E := B.tubeLift i p hp F hf (center x)

theorem core_agree (x : UnitAddCircle) : p (B.corePts i p hp F hf x) =
    p (B.corePts i p hp F hf (x+half)) := by
  unfold corePts
  rw [B.tube_proj,B.tube_proj]
  exact congrArg i ((B.fibers _ _).mpr (Or.inr (by simp [deck,center])))

theorem label_core_all (x : UnitAddCircle) :
    fiberPairLabel p v (B.corePts i p hp F hf x) (B.corePts i p hp F hf (x+half))
      (B.core_agree i p hp F hf x) =
    label (pointedSubgroup p v) (B.basedCore i p hp F hf α) := by
  let U : C(UnitAddCircle,E) := (B.tubeLift i p hp F hf).comp angularPoint
  let V : C(UnitAddCircle,E) := (B.tubeLift i p hp F hf).comp angularPartner
  have h := fiberPairLabel_eq_of_joined p v U V (B.core_agree i p hp F hf)
    (PathConnectedSpace.joined half x)
  refine h.trans ?_
  simpa only [U,V,ContinuousMap.comp_apply,angularPoint,angularPartner,ContinuousMap.coe_mk,
    half_add_half] using B.label_at_center i p hp F hf α

theorem core_self_dual :
    reverseLabel (pointedSubgroup p v) (label _ (B.basedCore i p hp F hf α)) =
      label _ (B.basedCore i p hp F hf α) := by
  rw [← B.label_at_center i p hp F hf α,← fiberPairLabel_swap]
  simpa only [corePts,zero_add] using (B.label_core_all i p hp F hf α 0).trans
    (B.label_at_center i p hp F hf α).symm

def coordinate : Coordinate (pointedSubgroup p v) :=
  ⟨label _ (B.basedCore i p hp F hf α),B.core_self_dual i p hp F hf α,
    mt (label_identity_iff _ _).mp nontriv⟩

variable (c : Continuous B.move)
abbrev labels := SpatialCount.mapLabel p v ((B.track c).intoAmbient i).map
    (B.lifted i p hp F hf c) (((B.track c).intoAmbient i).liftFrom_projects p hp F hf)

variable [T2Space S] (fi : Function.Injective f)

include hi fi in
theorem labels_eq (z : OrderedDouble ((B.track c).intoAmbient i).map) :
    B.labels i p hp F hf (v:=v) c z = label _ (B.basedCore i p hp F hf α) := by
  obtain ⟨x,rfl⟩ := (B.ambientOrdered c fi i hi).surjective z
  change fiberPairLabel p v (B.lifted i p hp F hf c (B.point x))
    (B.lifted i p hp F hf c (B.point (x+half))) _ = _
  generalize_proofs e
  revert e
  rw [B.at_center,B.at_center]
  intro e
  exact B.label_core_all i p hp F hf α x

include hi fi nontriv in
theorem parity [Finite (Crossed ((B.track c).intoAmbient i).map (pointedSubgroup p v)
    (B.labels i p hp F hf (v:=v) c))] :
    genericVector (B.labels i p hp F hf (v:=v) c) =
      Finsupp.single (B.coordinate i p hp F hf α nontriv) 1 := by
  let A := ((B.track c).intoAmbient i).map
  let d := B.labels i p hp F hf (v:=v) c
  let D := B.coordinate i p hp F hf α nontriv
  let C := Crossed A (pointedSubgroup p v) d
  let a := B.ambientOrdered c fi i hi
  let u := unorderedOf a (B.ambient_swap c fi i hi)
  letI : PathConnectedSpace (OrderedDouble A) := a.pathConnectedSpace
  letI : PathConnectedSpace (UnorderedDouble A) := u.symm.pathConnectedSpace
  let k : ConnectedComponents (UnorderedDouble A) := ConnectedComponents.mk (u.symm 0)
  have hk : componentSet k = Set.univ := Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  have ho : orderedOver k = Set.univ := by simp [orderedOver,hk]
  let w : C := ⟨(k,D),⟨(Homeomorph.setCongr hk).trans ((Homeomorph.Set.univ _).trans u)⟩,
    ho ▸ isConnected_univ,fun z _ => B.labels_eq i hi p hp F hf α c fi z⟩
  letI : Unique C := ⟨⟨w⟩,fun _ => component_injective (Subsingleton.elim _ _)⟩
  simp only [genericVector,Fintype.sum_unique]
  rfl

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [T2Space W] [CompactSpace S]
    (h : B.Smooth) (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

theorem final_injective : Function.Injective (B.finalMap (B.smooth h ef.contMDiff).continuous) :=
  B.inj_slice ef.isEmbedding.injective (t:=1) (by
    intro e
    have er : (1:ℝ) = 1/2 := congrArg Subtype.val e
    norm_num at er)

theorem value :
    qLiftInAmbient i hi (B.track (B.smooth h ef.contMDiff).continuous)
      p v hp F hf ef.isEmbedding.injective (B.final_injective h ef) (B.generic h ef) =
      Finsupp.single (B.coordinate i p hp F hf α nontriv) 1 := by
  let cont := (B.smooth h ef.contMDiff).continuous
  let A := B.track cont
  let L := B.lifted i p hp F hf cont
  letI := covered_hausdorff hp
  letI := ambient_different_lc i hi A L ef.isEmbedding.injective (B.final_injective h ef) (B.generic h ef)
  letI := SpatialCount.finite_crossed p v (A.intoAmbient i).map L
    ((A.intoAmbient i).liftFrom_projects p hp F hf) hp
  exact B.parity i hi p hp F hf α nontriv cont ef.isEmbedding.injective

end Patch
end SurfaceConcordance.Band
