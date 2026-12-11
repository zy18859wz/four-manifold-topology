import SurfaceConcordance.CellCompare
import SurfaceConcordance.CellLocalization

/-! Transport the sum over actual crossed circles and then pass to relative
classes by using a common generic representative. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set CategoryTheory Geometric Sphere SpatialCount CircleCount
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
  {U K : Set W} (D : Push U K) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
  (w : E) (u : pre U p) (ν : Path w u.val)
  [PathConnectedSpace E] [PathConnectedSpace (pre U p)]
  {f g : C(S,U)} (A : Track f g) (R : C(S,pre U p))
  (hr : (proj U p : pre U p → U) ∘ R = f) (F : C(S,E)) (hf : (p : E → W) ∘ F = (incl U).comp f)
  (same : ∀ s, (R s).val = F s) [T2Space S] [T2Space W] [CompactSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [ChartedSpace (Euc 4) U] [IsManifold (𝓡 4) ∞ U]
  (fi : Function.Injective f) (gi : Function.Injective g)

def pushVector := Relabel.vector (change D p w u ν) (membership D p hp w u ν)

include same in
theorem generic_compare (reg : Generic A) :
    pushVector D p hp w u ν (qLift A (proj U p) u (hp.restrictPreimage U) R hr fi gi reg) =
      qLiftInAmbient (incl U) Subtype.val_injective A p w hp F hf fi gi reg := by
  let T := A.intoAmbient (incl U)
  let q := proj U p
  let hq : IsCoveringMap (q : pre U p → U) := hp.restrictPreimage U
  let M := A.liftFrom q hq R hr
  let N := T.liftFrom p hp F hf
  let hm := A.liftFrom_projects q hq R hr
  let hn := T.liftFrom_projects p hp F hf
  let _ := covered_hausdorff hp
  let _ := different_lc A M fi gi reg
  let _ := ambient_different_lc (incl U) Subtype.val_injective A N fi gi reg
  let _ := finite_crossed q u A.map M hm hq
  let _ := finite_crossed p w T.map N hn hp
  apply Relabel.count (change D p w u ν) (membership D p hp w u ν) (incidences A)
    (mapLabel q u A.map M hm) (mapLabel p w T.map N hn) _
    (orderedIntoAmbient (incl U) Subtype.val_injective A).surjective
  intro z
  have h : (incl (pre U p)).comp M = N := lifted p hp A R hr F hf same
  have lemma' (L : C(S × I,E)) (pr : ∀ z, p (L z) = (T.map z).1)
      (eq : (incl (pre U p)).comp M = L) :
      mapLabel p w T.map L pr ((incidences A).pair z) =
        Relabel.labels (change D p w u ν) (membership D p hp w u ν) (mapLabel q u A.map M hm z) := by
    subst L
    exact (pair D p hp w u ν _ _ (spatialEq q A.map M hm z)).symm
  exact lemma' N hn h

variable [SecondCountableTopology S] [SecondCountableTopology U]
    [LocallyPathConnectedSpace W] (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)

include same in
theorem continuous_compare :
    pushVector D p hp w u ν
        (continuousQLift A (proj U p) u (hp.restrictPreimage U) R hr fi gi sf sg) =
      continuousQLiftInAmbient (incl U) IsEmbedding.subtypeVal A p w hp F hf fi gi sf sg := by
  obtain ⟨B,rel,gen⟩ := exists_generic A fi gi sf sg
  rw [continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ B rel gen,
    continuousQLiftInAmbient_eq _ _ _ _ _ _ _ _ _ _ _ _ B rel gen]
  exact generic_compare D p hp w u ν B R hr F hf same fi gi gen

end SurfaceConcordance.Interior
