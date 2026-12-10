import IXHyperDifferential
import VIIIDiscreteRigidity

/-! Hyperbolic volume invariance by the change-of-variables theorem, with no orientation condition. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open HyperJacobian

private def density (x : Coordinates) : ℝ≥0∞ := ENNReal.ofReal ((x 2)^3)⁻¹

private theorem volume_set {s : Set Upper} (hs : MeasurableSet s) :
    hyperbolicVolume s = ∫⁻ x in (Subtype.val '' s : Set Coordinates), density x := by
  rw [hyperbolicVolume, withDensity_apply _ hs]
  exact setLIntegral_subtype open_half.measurableSet s density

private theorem volume_image (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) {s : Set Upper}
    (hs : MeasurableSet s) : hyperbolicVolume (u '' s) = hyperbolicVolume s := by
  let t : Set Coordinates := Subtype.val '' s
  have ht : MeasurableSet t := (MeasurableEmbedding.subtype_coe open_half.measurableSet).measurableSet_image' hs
  have im : Subtype.val '' (u '' s) = lift u '' t := by
    rw [image_image,show (lift u '' t)= (lift u ∘ Subtype.val) '' s from image_image _ _ _]
    apply Set.image_congr
    intro x hx
    exact (lift_val u x).symm
  have deriv (x : Coordinates) (h : x∈t) : HasFDerivWithinAt (lift u) (fderiv ℝ (lift u) x) t x := by
    obtain ⟨p,_,rfl⟩:=h
    exact (differentiable u hu p).hasFDerivAt.hasFDerivWithinAt
  have inj : InjOn (lift u) t := by
    rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ he
    exact congrArg Subtype.val (u.injective (Subtype.ext (by simpa only [lift_val] using he)))
  rw [volume_set (u.measurableEmbedding.measurableSet_image' hs),volume_set hs,im,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht deriv inj density]
  apply setLIntegral_congr_fun ht
  rintro _ ⟨p,_,rfl⟩
  change ENNReal.ofReal |(fderiv ℝ (lift u) p.val).det| * density (lift u p.val) = density p.val
  rw [jacobian u hu p,lift_val,density,density,←ENNReal.ofReal_mul (pow_nonneg (div_pos (u p).property p.property).le 3)]
  congr 1
  field_simp [p.property.ne',(u p).property.ne']

/-- Every homeomorphism preserving the hyperbolic distance preserves the concrete
height-to-the-minus-three measure, in both orientations. -/
theorem volume_of_isometry (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) :
    MeasurePreserving u hyperbolicVolume hyperbolicVolume := by
  refine ⟨u.continuous.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply u.continuous.measurable hs]
  simpa only [u.surjective.image_preimage] using
    (volume_image u hu (u.continuous.measurable hs)).symm

/-- The asymmetric ordinary rigidity assertion with just a conjugating distance isometry.
Only the source action has finite covolume. -/
def IsometricRigidity : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (A : Lattice G) (B : DiscreteAction H) (e : G ≃* H),
    ∃ u : Upper ≃ₜ Upper, (∀ p q, coshDistance (u p) (u q)=coshDistance p q) ∧
      ∀ g p,u (A.rho g p)=B.rho (e g) (u p)

theorem IsometricRigidity.discrete (h : IsometricRigidity) : DiscreteRigidity := by
  intro G H _ _ A B e
  obtain ⟨u,hu,comm⟩:=h G H A B e
  exact ⟨u,hu,volume_of_isometry u hu,comm⟩
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.volume_of_isometry
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.IsometricRigidity.discrete
