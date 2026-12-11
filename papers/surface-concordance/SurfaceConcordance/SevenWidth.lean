import SurfaceConcordance.GraphSixAnnuli
import SurfaceConcordance.GraphSixBand
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Geometric Set Topology
open Klein (Ann Mobius V reflect rim)
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Width := ↥(Icc (-1/32:ℝ) (1/32))
def zeroW : Width := ⟨0,by constructor <;> norm_num⟩
def revW (w : Width) : Width :=
  ⟨-w.val,by constructor <;> linarith [w.property.1,w.property.2]⟩
theorem revW_revW (w : Width) : revW (revW w) = w := Subtype.ext (neg_neg _)
theorem revW_zero : revW zeroW = zeroW := Subtype.ext (neg_zero)
theorem revW_cont : Continuous revW := continuous_subtype_val.neg.subtype_mk _
def crossW : C(Width,I) :=
  ⟨fun w => ⟨1/2+4*w.val,by constructor <;> linarith [w.property.1,w.property.2]⟩,
    (show Continuous (fun w : Width => 1/2+4*w.val) by fun_prop).subtype_mk (fun w => by constructor <;> linarith [w.property.1,w.property.2])⟩
theorem crossW_zero : crossW zeroW = Concat.mid := by
  apply Subtype.ext
  norm_num [crossW,zeroW,Concat.mid,Concat.low]
theorem crossW_inj : Function.Injective crossW := by
  intro a b h
  have e : 1/2+4*a.val = 1/2+4*b.val := congrArg Subtype.val h
  exact Subtype.ext (by linarith only [e])
theorem longitude_crossW (w : Width) : longitude (crossW w) = ang w.val := by
  change ang (((1/2+4*w.val)-1/2)/4) = ang w.val
  congr 1
  ring

end SurfaceConcordance.GraphBuild.Cyclic
