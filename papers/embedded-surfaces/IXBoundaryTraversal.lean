import IXBankExtension
import IXSurfaceArcReflection
import Batteries.Tactic.OpenPrivate

/-! The signed degree and the direction of parametrization on a bank
circle. The signs refer to the winding of the actual counterclockwise turn. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.BoundaryTraversal
open RimIncidence Labels.MarkedCircle SurfaceBanks Rim.History.ArcMarked
open private Labels.MarkedCircle.positive from EmbeddedSurfaces.Surface.FillCircleStraighten
open private castCircle dir_degree from VIIIBoundaryInterpolation
open private degree_congr from VIIIBoundaryClassification

private def wrap (x : ℝ) : Circle := angleEquiv (x:C₁)
private theorem wrap_zero : wrap 0=1 := by
  simp [wrap,angleEquiv,AddCircle.homeomorphCircle_apply]
private theorem wrap_turn (x : I) : wrap x.val=Rim.Cutoff.turn x := by
  simp [wrap,angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Rim.Cutoff.turn]

/-- A normalized increasing lift after exactly the reflection, if any,
indicated by the signed degree. -/
private theorem lift_data (v : Circle≃ₜCircle) (base : v 1=1) :
    ∃ (b : Bool) (L : ℝ≃ₜℝ), StrictMono L ∧ L 0=0 ∧ L 1=1 ∧
      signedDegree (v:C(_,_))=.ofAdd (if b then -1 else 1) ∧
      ∀ x, ((L x:ℝ):C₁)=direction b (angleEquiv.symm (v (wrap x))) := by
  let c := (angleEquiv.trans v).trans angleEquiv.symm
  have ang : angleEquiv 0=1 := by simpa [wrap] using wrap_zero
  have cz : c 0=0 := by change angleEquiv.symm (v (angleEquiv 0))=0; rw [ang,base]; exact angleEquiv.symm_apply_eq.mpr ang.symm
  obtain ⟨b,L,increasing,z,o,over⟩ := normalized c cz
  obtain ⟨J,jz,jo,_,_⟩ := Labels.MarkedCircle.positive (f:=c.trans (direction b)) L increasing z o over
  have ds : (direction b).symm=direction b := by cases b <;> rfl
  have hom : (v:C(Circle,Circle)).Homotopic (castCircle (direction b):C(_,_)) := by
    refine ⟨{ toFun := fun p => angleEquiv ((direction b).symm ((J.atTime p.1).val (angleEquiv.symm p.2)))
              continuous_toFun := angleEquiv.continuous.comp ((direction b).symm.continuous.comp
                (J.forward.comp (continuous_fst.prodMk (angleEquiv.symm.continuous.comp continuous_snd))))
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro w
      rw [jz]
      change angleEquiv ((direction b).symm ((direction b) (c (angleEquiv.symm w))))=_
      rw [Homeomorph.symm_apply_apply]
      simp [c]
    · intro w
      rw [jo,ds]
      rfl
  exact ⟨b,L,increasing,z,o,(degree_congr hom).trans (dir_degree b),over⟩

theorem same_traversal (v : Circle≃ₜCircle) (base : v 1=1)
    (pos : signedDegree (v:C(_,_))=.ofAdd 1) :
    SameTraversal (Rim.Cutoff.turn.map v.continuous) Rim.Cutoff.turn := by
  obtain ⟨b,L,inc,z,o,d,lift⟩ := lift_data v base
  cases b with
  | true =>
    rw [pos] at d
    have bad := congrArg Multiplicative.toAdd d
    exact False.elim (by change (1:ℤ)= -1 at bad; omega)
  | false =>
    let m : C(I,I) := ⟨fun t => ⟨L t.val,⟨z ▸ inc.monotone t.property.1,o ▸ inc.monotone t.property.2⟩⟩,
      (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨m,Subtype.ext z,Subtype.ext o,?_⟩
    intro t
    change v (Rim.Cutoff.turn t)=Rim.Cutoff.turn (m t)
    rw [←wrap_turn,←wrap_turn]
    exact (angleEquiv.apply_symm_apply _).symm.trans (congrArg angleEquiv (lift t.val).symm)

private def centered (v : Circle≃ₜCircle) (p : Circle) : Circle≃ₜCircle :=
  ((Homeomorph.mulLeft p).trans v).trans (Homeomorph.mulLeft (v p)⁻¹)

private theorem centered_degree (v : Circle≃ₜCircle) (p : Circle) :
    signedDegree (centered v p:C(_,_))=signedDegree (v:C(_,_)) := by
  let a := PathConnectedSpace.somePath p 1
  let b := PathConnectedSpace.somePath (v p)⁻¹ 1
  apply degree_congr
  exact ⟨{toFun := fun u => b u.1 * v (a u.1 * u.2)
          continuous_toFun := by fun_prop
          map_zero_left := by intro w; simp [centered,a.source,b.source]
          map_one_left := by intro w; simp [a.target,b.target]}⟩

private theorem centered_one (v : Circle≃ₜCircle) (p : Circle) : centered v p 1=1 := by simp [centered]

/-- Homeomorphisms carrying one locally parametrized arc onto the same
arc in opposite directions have opposite signed degrees. Only the source
arc needs an injectivity test. -/
theorem opposite (h k : Circle≃ₜCircle) (f g : C(ℝ,Circle)) (inj : Injective f)
    (forward : ∀ t∈Icc (-1:ℝ) 1, h (f t)=g t)
    (reverse : ∀ t∈Icc (-1:ℝ) 1, k (f t)=g (-t)) :
    signedDegree (k:C(_,_))=(signedDegree (h:C(_,_)))⁻¹ := by
  let p:=f 0
  have z0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have joint : h p=k p := (forward 0 z0).trans (by simpa using (reverse 0 z0).symm)
  obtain ⟨b,H,iH,zH,_,dH,cH⟩:=lift_data (centered h p) (centered_one h p)
  obtain ⟨c,K,iK,zK,_,dK,cK⟩:=lift_data (centered k p) (centered_one k p)
  rw [centered_degree] at dH dK
  have contra : b≠c := by
    rintro rfl
    let F : C(ℝ,C₁) := ⟨fun t=>angleEquiv.symm (p⁻¹*f t),by fun_prop⟩
    have zero : F 0=0 := by
      change angleEquiv.symm ((f 0)⁻¹ * f 0)=_
      rw [inv_mul_cancel]; apply angleEquiv.symm_apply_eq.mpr
      simpa [wrap] using wrap_zero.symm
    obtain ⟨A,⟨base,over⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts F 0 0 (by simpa using zero.symm)
    have fa (t : ℝ) : wrap (A t)=p⁻¹*f t := by
      change angleEquiv ((A t:ℝ):C₁)=_
      rw [show ((A t:ℝ):C₁)=F t from congrFun over t]
      exact angleEquiv.apply_symm_apply _
    have ai : Injective A := by
      intro x y eq
      apply inj
      exact mul_left_cancel ((fa x).symm.trans ((congrArg wrap eq).trans (fa y)))
    have cross (t : I) : ((H (A t.val):ℝ):C₁)=((K (A (-t.val)):ℝ):C₁) := by
      rw [cH,cK,fa,fa]
      change direction _ (angleEquiv.symm ((h p)⁻¹*h (p*(p⁻¹*f t.val))))=
        direction _ (angleEquiv.symm ((k p)⁻¹*k (p*(p⁻¹*f (-t.val)))))
      have lt : t.val ∈ Icc (-1:ℝ) 1 := ⟨by linarith [t.property.1],t.property.2⟩
      have rt : -t.val ∈ Icc (-1:ℝ) 1 := ⟨by linarith [t.property.2],by linarith [t.property.1]⟩
      rw [mul_inv_cancel_left,mul_inv_cancel_left,joint,forward t.val lt,reverse (-t.val) rt,neg_neg]
    have liftEq : (fun t:I=>H (A t.val))=fun t:I=>K (A (-t.val)) := by
      apply (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
        (H.continuous.comp (A.continuous.comp continuous_subtype_val))
        (K.continuous.comp (A.continuous.comp continuous_subtype_val.neg)) (funext cross) 0
      simp [base,zH,zK]
    have endEq : H (A 1)=K (A (-1)) := congrFun liftEq 1
    rcases A.continuous.strictMono_of_inj ai with asc|dec
    · have hpos := iH (asc (by norm_num : (0:ℝ)<1))
      have hneg := iK (asc (by norm_num : (-1:ℝ)<0))
      rw [base,zH,endEq] at hpos
      rw [base,zK] at hneg
      linarith
    · have hneg := iH (dec (by norm_num : (0:ℝ)<1))
      have hpos := iK (dec (by norm_num : (-1:ℝ)<0))
      rw [base,zH,endEq] at hneg
      rw [base,zK] at hpos
      linarith
  rw [dK,dH]
  cases b <;> cases c <;> simp_all
end EmbeddedSurfaces.Geometry.PhaseIX.BoundaryTraversal
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.BoundaryTraversal.same_traversal
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.BoundaryTraversal.opposite
