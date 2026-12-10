import EmbeddedSurfaces.Geometry.RimPreferredPeripheral

/-! Geometric input for a closed knot presented by a straight-ended
framed arc. Only the tubular geometry and puncture coordinates are stored.
Incompressibility is a separate statement on the closed knot. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim
open OrientedCap RimIncidence
structure FramedPresentation (K : ClassicalKnot) where
  arc : LongArc
  cutoff : Cutoff arc
  tube : FramedTube cutoff
  puncturePoint : StandardSphere 1
  sourceAxes : Euclid 1 ≃L[ℝ] ℝ
  ambientAxes : Euclid 3 ≃L[ℝ] Slice
  image_eq : range arc.arc = range (puncturedKnot K puncturePoint sourceAxes ambientAxes)

namespace FramedPresentation
variable {K : ClassicalKnot} (P : FramedPresentation K)
/-- Applies to any framing, hence also to the twist picked by the actual
meridional character. The hypothesis concerns boundary tori in S³. -/
theorem infinite (inc : IncompressiblePeriphery K) (T : FramedTube P.cutoff) :
    orderOf (T.framedLongitude 1)=0 := by
  obtain ⟨b⟩ := exists_box T
  exact order_of_periphery b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq inc

/-- The actual based meridian and longitude have independent coordinates
on the capped torus. For a normalized frame, these two tests identify the
unique preferred torus element at the chosen basepoint. -/
theorem unique_preferred_class (T : FramedTube P.cutoff)
    (χ : Loops _ (FramedTube.endCircle P.cutoff 1) →* Zc)
    (pos : χ (meridian (FramedTube.endCircle P.cutoff) 1)=.ofAdd 1) :
    let N := T.normalizedTube χ
    ∃ b : Box N, ∃ η : Loops (Circle × Circle) ((1:Circle),(1:Circle)) →* Zc,
      η normalClass=.ofAdd 1 ∧ η parallelClass=1 ∧
      (∀ u, (edge 1 1 u).2=.ofAdd 1 → η u=1 → u=parallelClass) ∧
      let E := presentedComplement P.arc K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
      let h := (track N ⟨b.R,b.large.le⟩ 1).map E.continuous
      let t := torus b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
      RoofStep.rebase h (onLoops t (1,1) parallelClass)=onLoops (E : C(OpenComplement P.arc.arc,OpenComplement K.val)) _ (N.constantLongitude 1) := by
  intro N
  obtain ⟨b⟩ := exists_box N
  let t := boundary N ⟨b.R,b.large.le⟩
  let h := track N ⟨b.R,b.large.le⟩ 1
  let η := χ.comp ((RoofStep.rebase h).toMonoidHom.comp (onLoops t (1,1)))
  have one : η parallelClass=1 := by
    apply (congrArg χ ((congrArg (RoofStep.rebase h) (torus_generators t).1).trans (boundary_longitude N ⟨b.R,b.large.le⟩ 1))).trans
    exact T.normalized_longitude χ pos
  have mu : η normalClass=.ofAdd 1 := by
    apply (congrArg χ ((congrArg (RoofStep.rebase h) (torus_generators t).2).trans (boundary_meridian N ⟨b.R,b.large.le⟩))).trans
    exact pos
  refine ⟨b,η,mu,one,fun u => primitive_unique η mu one u,?_⟩
  dsimp only
  let E := presentedComplement P.arc K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
  let h' := h.map E.continuous
  let t' := torus b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
  exact (congrArg (RoofStep.rebase h') (torus_generators t').1).trans (marked b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq).1
end FramedPresentation
end EmbeddedSurfaces.Geometry.Rim
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.infinite
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.unique_preferred_class
