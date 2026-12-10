import VIIIBoundaryClassification
import MeridianVIIDegree
import EmbeddedSurfaces.Surface.FillCircleStraighten

/-! Isotopy of unbased boundary parametrizations of the same signed degree,
and extension of the two parametrizations over the actual annulus. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceBanks
open RimIncidence Rim.RoofStep Rim.VerticalMeridian MeridianBoundary.Normalized
open Labels.MarkedCircle

private abbrev All (X : Type) [TopologicalSpace X] := (⊤ : Subgroup (X≃ₜX))
private def castCircle (f : C₁≃ₜC₁) : Circle≃ₜCircle :=
  (angleEquiv.symm.trans f).trans angleEquiv

private theorem canonical (f : Circle≃ₜCircle) :
    ∃ b : Bool, ∃ H : Family (All Circle), (H.atTime 0).val=f ∧
      (H.atTime 1).val=castCircle (direction b) := by
  let k := (angleEquiv.trans f).trans angleEquiv.symm
  let a := k 0
  let e := k.trans (Homeomorph.addLeft (-a))
  have h0 : e 0=0 := by change -a+a=0; simp
  obtain ⟨b,J,start,finish,_,_⟩:=straighten e h0
  let p := PathConnectedSpace.somePath a (0:C₁)
  let T (t : I) := (J.atTime t).val.trans (Homeomorph.addLeft (p t))
  let H : Family (All Circle) := {
    atTime t:=⟨castCircle (T t),Subgroup.mem_top _⟩
    forward:=angleEquiv.continuous.comp ((p.continuous.comp continuous_fst).add
      (J.forward.comp (continuous_fst.prodMk (angleEquiv.symm.continuous.comp continuous_snd))))
    backward:=angleEquiv.continuous.comp (J.backward.comp (continuous_fst.prodMk
      ((p.continuous.comp continuous_fst).neg.add (angleEquiv.symm.continuous.comp continuous_snd)))) }
  refine ⟨b,H,?_,?_⟩
  · apply Homeomorph.ext
    intro z
    change angleEquiv (p 0+(J.atTime 0).val (angleEquiv.symm z))=_
    rw [start,p.source]
    change angleEquiv (a+(-a+k (angleEquiv.symm z)))=f z
    rw [add_neg_cancel_left]
    simp [k]
  · apply Homeomorph.ext
    intro z
    change angleEquiv (p 1+(J.atTime 1).val (angleEquiv.symm z))=_
    rw [finish,p.target,zero_add]; rfl

private theorem isoDegree (H : Family (All Circle)) :
    signedDegree ((H.atTime 0).val:C(_,_))=signedDegree ((H.atTime 1).val:C(_,_)) := by
  apply homotopic_value (winding 1).toMonoidHom (PathConnectedSpace.somePath _ _) (PathConnectedSpace.somePath _ _)
  exact ⟨{toFun:=fun p=>(H.atTime p.1).val p.2,continuous_toFun:=H.forward,
          map_zero_left:=fun _=>rfl,map_one_left:=fun _=>rfl}⟩

private theorem power_degree (n : ℤ) : signedDegree (powerCircle n)=.ofAdd n := by
  let a:=powerWhisker n
  obtain ⟨p,hp⟩:=Quotient.exists_rep a
  have same:=homotopic_value (f:=powerCircle n) (g:=powerCircle n) (winding 1).toMonoidHom
    (PathConnectedSpace.somePath 1 (powerCircle n 1)) p (.refl _)
  apply same.trans
  change .mk p=powerWhisker n at hp
  rw [←MeridianBoundary.Normalized.degree n,←hp]
  rfl

private theorem dir_degree (b : Bool) :
    signedDegree (castCircle (direction b):C(_,_))=.ofAdd (if b then -1 else 1) := by
  rw [←power_degree]
  apply congrArg signedDegree
  apply ContinuousMap.ext
  intro z
  cases b
  · change angleEquiv (angleEquiv.symm z)=z^(1:ℤ)
    simp
  · change angleEquiv (-(angleEquiv.symm z))=z^(-1:ℤ)
    have neg (a : C₁) : angleEquiv (-a)=(angleEquiv a)⁻¹ := by
      simpa only [angleEquiv,AddCircle.homeomorphCircle_apply] using AddCircle.toCircle_neg a
    rw [neg,Homeomorph.apply_symm_apply,zpow_neg_one]

/-- Every pair of circle homeomorphisms with the same degree in the
based-meridian convention is joined through homeomorphisms, with both
the evaluations and their inverses jointly continuous. -/
theorem boundary_isotopy (f g : Circle≃ₜCircle)
    (h : signedDegree (f:C(_,_))=signedDegree (g:C(_,_))) :
    ∃ H : Family (All Circle), (H.atTime 0).val=f ∧ (H.atTime 1).val=g := by
  obtain ⟨b,J,j₀,j₁⟩:=canonical f
  obtain ⟨c,K,k₀,k₁⟩:=canonical g
  have fj:=isoDegree J
  have gk:=isoDegree K
  rw [j₀,j₁,dir_degree] at fj
  rw [k₀,k₁,dir_degree] at gk
  have signs:=congrArg Multiplicative.toAdd ((fj.symm.trans h).trans gk)
  obtain rfl : b=c := by cases b <;> cases c <;> first | rfl | exact (by norm_num at signs)
  let G := Family.constant (H:=All Circle) ⟨g,Subgroup.mem_top _⟩
  refine ⟨G.mul (K.inv.mul J),?_,?_⟩
  · change g*((K.atTime 0).val⁻¹*(J.atTime 0).val)=f
    rw [k₀,j₀,mul_inv_cancel_left]
  · change g*((K.atTime 1).val⁻¹*(J.atTime 1).val)=g
    rw [j₁,k₁,inv_mul_cancel,mul_one]

/-- The signed positive meridian integer classifies the isotopy components
of the full circle homeomorphism group. -/
theorem boundary_isotopy_iff (f g : Circle≃ₜCircle) :
    (∃ H : Family (All Circle), (H.atTime 0).val=f ∧ (H.atTime 1).val=g) ↔
    signedDegree (f:C(_,_))=signedDegree (g:C(_,_)) := by
  refine ⟨?_,boundary_isotopy f g⟩
  rintro ⟨H,h₀,h₁⟩
  simpa only [h₀,h₁] using isoDegree H

/-- Product annulus extension with literal marked boundary values.
The height coordinate is fixed throughout. -/
theorem annulus_extension (f g : Circle≃ₜCircle)
    (h : signedDegree (f:C(_,_))=signedDegree (g:C(_,_))) :
    ∃ e : I × Circle ≃ₜ I × Circle, (∀ x,(e x).1=x.1) ∧
       (∀ z,e (0,z)=(0,f z)) ∧ ∀z,e (1,z)=(1,g z) := by
  obtain ⟨H,hs,ht⟩:=boundary_isotopy f g h
  let e : I×Circle≃ₜI×Circle :=
    {toEquiv:=Equiv.prodShear (Equiv.refl _) (fun t=>(H.atTime t).val.toEquiv)
     continuous_toFun:=continuous_fst.prodMk H.forward
     continuous_invFun:=continuous_fst.prodMk H.backward}
  exact ⟨e,fun _=>rfl,fun z=>Prod.ext rfl (congrArg (fun k : Circle≃ₜCircle=>k z) hs),
    fun z=>Prod.ext rfl (congrArg (fun k : Circle≃ₜCircle=>k z) ht)⟩

end EmbeddedSurfaces.Geometry.SurfaceBanks
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.boundary_isotopy_iff
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.annulus_extension
