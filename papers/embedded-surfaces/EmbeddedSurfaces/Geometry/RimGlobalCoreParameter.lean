import EmbeddedSurfaces.Geometry.RimPresentedOrientation

/-! The upper return of the capped core crosses the puncture and follows
the two straight tails. Together with cap_parameter this identifies the
parameter of the closed classical knot on the whole capped circle. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.FramedPresentation
open OrientedCap
variable {K : ClassicalKnot} (P : FramedPresentation K)
local notation "d" => puncture P.puncturePoint P.sourceAxes
local notation "a" => puncture (K.val P.puncturePoint) P.ambientAxes

theorem punctured_injective : Injective (puncturedKnot K P.puncturePoint P.sourceAxes P.ambientAxes) := by
  have mem (t : ℝ) : (d).symm t≠P.puncturePoint := by
    have h := (d).map_target (x:=t) (by simp)
    simpa using h
  intro t u eqn
  apply (d).symm.injOn (by simp) (by simp)
  apply K.property.isEmbedding.injective
  apply (a).injOn _ _ eqn <;> simp only [puncture_source,mem_compl_iff,mem_singleton_iff] <;>
    exact fun e => mem _ (K.property.isEmbedding.injective e)

theorem axial_bijective : Bijective (axialParameter P) := by
  refine ⟨(axial_signed P).elim StrictMono.injective StrictAnti.injective,?_⟩
  intro t
  obtain ⟨u,hu⟩ := (show puncturedKnot K P.puncturePoint P.sourceAxes P.ambientAxes t ∈ range P.arc.arc from
    P.image_eq.symm ▸ mem_range_self t)
  exact ⟨u,punctured_injective P ((axial_agrees P u).symm.trans hu)⟩

private theorem radial_tail {R u : ℝ} (nz : u≠0) : radial R (u,0) = (R^2/u,0) := by
  apply Prod.ext
  · change R ^ 2 / ‖(u,(0:ℂ))‖^2 * u=_
    simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,max_eq_left (abs_nonneg u),sq_abs]
    field_simp
  · simp [radial]

private theorem lower_parameter (t : ℝ) : (a).symm (P.arc.arc t)=K.val ((d).symm (axialParameter P t)) := by
  have h := (d).map_target (x:=axialParameter P t) (by simp)
  have hh : (d).symm (axialParameter P t)≠P.puncturePoint := by simpa using h
  rw [axial_agrees P t]
  apply (a).left_inv
  simpa using fun e => hh (K.property.isEmbedding.injective e)

theorem cap_return {T : FramedTube P.cutoff} (b : Box T) (z : Circle) (upper : 0≤(z:ℂ).im) :
    parameter b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq z =
      if axial b z=0 then P.puncturePoint else
      (d).symm (axialParameter P (b.R^2/axial b z)) := by
  apply K.property.isEmbedding.injective
  rw [core_parameter]
  change ambient (K.val P.puncturePoint) P.ambientAxes (core b z)=_
  rw [core_upper b z upper]
  split_ifs with zero
  · rw [zero]
    change ambient _ _ (pole b.R 0)=_
    rw [show pole b.R 0=(∞ : OnePoint Slice) from ite_eq_left rfl]
    rfl
  · have ne0 : (axial b z,(0:ℂ))≠0 := fun e => zero (congrArg Prod.fst e)
    rw [pole,ite_eq_right ne0,radial_tail zero]
    have bound : |axial b z|≤b.R := by
      rw [axial,abs_mul,abs_of_pos b.positive]
      exact mul_le_of_le_one_right b.positive.le (by simpa using Complex.abs_re_le_norm (z:ℂ))
    have large : b.R≤|b.R^2/axial b z| := by
      rw [abs_div,abs_of_nonneg (sq_nonneg _),le_div_iff₀ (abs_pos.mpr zero),sq]
      exact mul_le_mul_of_nonneg_left bound b.positive.le
    have st := P.arc.straightOutside _ (P.cutoff.large.trans (P.cutoff.hr.trans b.large).le |>.trans large)
    exact (congrArg (fun v : Slice => (a).symm v) st.symm).trans (lower_parameter P _)

end EmbeddedSurfaces.Geometry.Rim.FramedPresentation
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.axial_bijective
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.cap_return
