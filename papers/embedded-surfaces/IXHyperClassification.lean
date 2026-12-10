import IXHyperFrameStabilizer

/-! Every positive distance isometry of the given upper-half-space model is a
projective matrix transformation. No Lie group identification is assumed. -/
noncomputable section
open Set Function Filter Topology Matrix
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
open Frames
open HyperJacobian
open private signedDet positive_iff from IXHyperJacobianSign
open private flipFun from IXHyperMobius

theorem reflection_negative : ¬IsPositive reflection := by
  let v : Fin 3 → ℝ := fun i=>if i=1 then -1 else 1
  let m := Matrix.diagonal v
  let L : Coordinates →L[ℝ] Coordinates := (Matrix.toLin' m).toContinuousLinearMap
  have same : lift reflection =ᶠ[𝓝 origin.val] ⇑L := by
    filter_upwards [open_half.mem_nhds (x:=origin.val) origin.property] with x hx
    let p : Upper:=⟨x,hx⟩
    change lift reflection p.val=L p.val
    rw [lift_val]
    funext i
    change (flipFun p).val i = (Matrix.toLin' m p.val) i
    rw [Matrix.toLin'_apply]
    change (if i=1 then -p.val i else p.val i)=(Matrix.diagonal v *ᵥ p.val) i
    rw [Matrix.mulVec_diagonal]
    by_cases hi:i=1 <;> simp [v,hi]
  have e : L.det= -1 := by
    change (Matrix.toLin' m).det=_
    rw [LinearMap.det_toLin',Matrix.det_diagonal,Fin.prod_univ_three]
    norm_num [v]
  intro pos
  have h:=(positive_iff reflection reflection_distance).1 pos origin
  change 0<(fderiv ℝ (lift reflection) origin.val).det at h
  rw [same.fderiv_eq,L.hasFDerivAt.fderiv,e] at h
  norm_num at h

private def adjust (a : SL) (u : Upper ≃ₜ Upper) := slAction a⁻¹ * u
private theorem undo (a : SL) (u : Upper ≃ₜ Upper) : slAction a * adjust a u=u := by
  simp [adjust]
private theorem fix_adjust (a : SL) (u : Upper ≃ₜ Upper) (p : Upper) (h : slAction a p = u p) :
    adjust a u p=p := by
  change slAction a⁻¹ (u p)=p
  rw [←h,map_inv]
  exact (slAction a).symm_apply_apply _
private theorem metric_adjust (a : SL) {u : Upper ≃ₜ Upper} (h : MetricMap u) : MetricMap (adjust a u) :=
  fun p q=>(sl_distance a⁻¹ (u p) (u q)).trans (h p q)
private theorem pos_adjust (a : SL) {u : Upper ≃ₜ Upper} (h : MetricMap u) (pos : IsPositive u) :
    IsPositive (adjust a u) := positive_mul _ _ (sl_distance _) h (sl_positive _) pos

/-- Distance and positive Jacobian alone identify an actual determinant-one matrix
acting as the given homeomorphism at every point. -/
theorem classification : Classification := by
  intro u metric pos
  obtain ⟨a,ha⟩:=move_origin (u origin)
  let u₁:=adjust a u
  have m₁ : MetricMap u₁ := metric_adjust a metric
  have o₁ : u₁ origin=origin := fix_adjust a u origin ha
  have d:=m₁ top origin
  rw [o₁] at d
  obtain ⟨b,bo,bt⟩:=rotate_top (u₁ top) d
  let u₂:=adjust b u₁
  have m₂ : MetricMap u₂ := metric_adjust b m₁
  have o₂ : u₂ origin=origin := fix_adjust b u₁ origin (bo.trans o₁.symm)
  have t₂ : u₂ top=top := fix_adjust b u₁ top bt
  obtain ⟨c,co,ct,ce⟩:=rotate_east m₂ o₂ t₂
  have fix := fixed3 (metric_adjust c m₂) (fix_adjust c u₂ origin (co.trans o₂.symm))
    (fix_adjust c u₂ top (ct.trans t₂.symm)) (fix_adjust c u₂ east ce)
  have positive := pos_adjust c m₂ (pos_adjust b m₁ (pos_adjust a metric pos))
  have eqn:=fix.resolve_right (fun e=>reflection_negative (e ▸ positive))
  have z:=undo c u₂
  rw [eqn,mul_one] at z
  exact ⟨a*(b*c),by rw [map_mul,map_mul,z,show slAction b*u₂=u₁ from undo b u₁,show slAction a*u₁=u from undo a u]⟩

def standard : MatrixAction := canonical classification

/-- The identification with PSL₂(ℂ) on the exact metric and orientation in the principal statements. -/
theorem general_isometry_group : GeneralIsometryGroup := (chart standard).isometries

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.classification
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.general_isometry_group
