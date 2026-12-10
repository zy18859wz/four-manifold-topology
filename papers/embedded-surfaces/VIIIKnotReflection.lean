import ClassicalKnotInputs
import EmbeddedSurfaces.Geometry.NormalTubeReflection

/-! Reflection of a framed long knot, including the exact orientation of its
slice meridian and the original closed knot in its puncture coordinates. -/
noncomputable section
open Set Function Filter Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.LongReflection
open Rim RimIncidence Cutoff
def flip : Slice ≃L[ℝ] Slice := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE

@[simp] theorem flip_apply (x : Slice) : flip x = (x.1,conj x.2) := rfl
private theorem twice (x : Slice) : flip (flip x)=x := by simp
private theorem norm_flip (x : Slice) : ‖flip x‖=‖x‖ := by simp [Prod.norm_def]

def diffeo : Slice ≃ₘ⟮sliceModel,sliceModel⟯ Slice where
  toFun := flip
  invFun := flip
  left_inv := twice
  right_inv := twice
  contMDiff_toFun := flip.contDiff.contMDiff
  contMDiff_invFun := flip.contDiff.contMDiff

def arc (k : LongArc) : LongArc where
  arc := flip ∘ k.arc
  injective := flip.injective.comp k.injective
  straightOutside t ht := by simp [k.straightOutside t ht,straight]
  localForm t := by
    obtain ⟨d,hd,agree⟩:=k.localForm t
    refine ⟨d.trans diffeo.toPartialDiffeomorph,⟨hd,mem_univ _⟩,?_⟩
    exact agree.fun_comp flip

def cutoff {k : LongArc} (s : Cutoff k) : Cutoff (arc k) where
  radius := s.radius
  large := s.large
  bounded x hx := (norm_flip _).trans_le (s.bounded x hx)

def tube {k : LongArc} {s : Cutoff k} (T : FramedTube s) : FramedTube (cutoff s) where
  tube := (diffeo.toPartialDiffeomorph.trans T.tube).trans diffeo.toPartialDiffeomorph
  domain := by
    ext x
    change ((x ∈ univ ∧ flip x ∈ T.tube.source) ∧ _ ∈ univ) ↔ _
    simp [T.domain,Metric.mem_ball]
  center u := by
    change flip (T.tube (flip (u,0)))=flip (k.arc u)
    simp [T.center]
  ends u hu z hz := by
    change flip (T.tube (flip (u,z)))=_
    change flip (T.tube (u,conj z))=(u,s.d • z)
    rw [T.ends u hu _ (by simpa using hz)]
    simp

def frame {K : ClassicalKnot} (P : FramedPresentation K) : FramedPresentation K where
  arc := arc P.arc
  cutoff := cutoff P.cutoff
  tube := tube P.tube
  puncturePoint := P.puncturePoint
  sourceAxes := P.sourceAxes
  ambientAxes := P.ambientAxes.trans flip
  image_eq := by
    change range (flip ∘ P.arc.arc) = range (flip ∘ puncturedKnot K P.puncturePoint P.sourceAxes P.ambientAxes)
    simp only [range_comp, P.image_eq]

def exterior (k : LongArc) : OpenComplement (arc k).arc ≃ₜ OpenComplement k.arc where
  toFun x := ⟨flip x.val,by
    rintro ⟨t,h⟩
    exact x.property ⟨t,(congrArg flip h).trans (twice _)⟩⟩
  invFun x := ⟨flip x.val,by
    rintro ⟨t,h⟩
    exact x.property ⟨t,(twice _).symm.trans ((congrArg flip h).trans (twice _))⟩⟩
  left_inv x := Subtype.ext (twice _)
  right_inv x := Subtype.ext (twice _)
  continuous_toFun := (flip.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (flip.continuous.comp continuous_subtype_val).subtype_mk _

theorem reflected_circle {k : LongArc} (s : Cutoff k) (z : Circle) :
    exterior k ((cutoff s).normalCircle z)=s.normalCircle z⁻¹ := by
  apply Subtype.ext
  change flip ((0:ℝ),s.d • (z:ℂ))=(0,s.d • ((z⁻¹:Circle):ℂ))
  rw [Circle.coe_inv_eq_conj]
  simp

end EmbeddedSurfaces.Geometry.KnotChoice.LongReflection
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongReflection.frame
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongReflection.reflected_circle
