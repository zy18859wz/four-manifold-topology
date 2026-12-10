import EmbeddedSurfaces.Geometry.RimKnotPresentation
/-! A framed long arc can present the knot type by any ambient homeomorphism
of compactifications. The axis need not already be straight in the particular
stereographic coordinates of the input classical embedding. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OnePoint OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim
open OrientedCap RimIncidence
structure AmbientPresentation (K : ClassicalKnot) where
  arc : LongArc
  cutoff : Cutoff arc
  tube : FramedTube cutoff
  ambient : OnePoint Slice ≃ₜ StandardSphere 3
  image_eq : ambient '' insert (∞ : OnePoint Slice) ((↑) '' range arc.arc)=range K.val

namespace AmbientPresentation
variable {K : ClassicalKnot} (P : AmbientPresentation K)

private theorem outside (x : OpenComplement P.arc.arc) : P.ambient (x.val : OnePoint Slice) ∉ range K.val := by
  rw [← P.image_eq]
  rintro ⟨y,hy,e⟩
  have eqn := P.ambient.injective e
  rw [eqn] at hy
  rcases hy with h|⟨z,hz,ez⟩
  · exact OnePoint.coe_ne_infty _ h
  · exact x.property (OnePoint.coe_injective ez ▸ hz)

def complementMap : C(OpenComplement P.arc.arc, OpenComplement K.val) :=
  ⟨fun x => ⟨_,outside P x⟩,
   (P.ambient.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)).subtype_mk _⟩

private theorem factor_injective {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : X) (hinj : Injective (onLoops (g.comp f) x)) :
    Injective (onLoops f x) := by
  intro u v h
  apply hinj
  rw [onLoops_comp, onLoops_comp, h]

theorem infinite (inc : IncompressiblePeriphery K) (T : FramedTube P.cutoff) :
    orderOf (T.framedLongitude 1)=0 := by
  obtain ⟨b⟩ := exists_box T
  let e : C(Circle × Disk, StandardSphere 3) := (P.ambient : C(_, _)).comp ⟨_,continuous_assemble b⟩
  let r : Width P.cutoff := ⟨b.R,b.large.le⟩
  let t := (P.complementMap).comp (boundary T r)
  have image : range (fun z : Circle => e (z,origin))=range K.val := by
    change range (P.ambient ∘ core b)=_
    rw [range_comp,core_range,P.image_eq]
  have inj := inc e (P.ambient.isEmbedding.comp (embedding b)) image t (fun z w => congrArg P.ambient (attach T b z w))
  have incb : Injective (onLoops (boundary T r) ((1:Circle),(1:Circle))) :=
    factor_injective (boundary T r) P.complementMap _ inj
  have marked := (congrArg (RoofStep.rebase (track T r 1)) (torus_generators (boundary T r)).1).trans (boundary_longitude T r 1)
  rw [← marked,(RoofStep.rebase _).orderOf_eq,orderOf_injective _ incb,parallel_infinite]

end AmbientPresentation
end EmbeddedSurfaces.Geometry.Rim
#print axioms EmbeddedSurfaces.Geometry.Rim.AmbientPresentation.infinite
