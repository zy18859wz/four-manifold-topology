import SeedHomology
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import EmbeddedSurfaces.Geometry.RimFraming

/-! A primitive angular class can be oriented by identity or inversion on the
standard smooth circle. The homotopy is free and applies to unbased maps. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.CircleSlope
open Rim.Cutoff RimIncidence TauCeti.HurewiczOne

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by simp⟩

def reparam : Bool → Circle ≃ₘ⟮𝓡 1,𝓡 1⟯ Circle
  | false => Diffeomorph.refl (𝓡 1) Circle ∞
  | true =>
    { toFun := (·⁻¹)
      invFun := (·⁻¹)
      left_inv := inv_inv
      right_inv := inv_inv
      contMDiff_toFun := contMDiff_inv _ _
      contMDiff_invFun := contMDiff_inv _ _ }

def parameter (b : Bool) : C(Circle,Circle) := ⟨reparam b,(reparam b).continuous⟩

@[simp] theorem reparam_one (b : Bool) : reparam b 1=1 := by cases b; rfl; exact inv_one
@[simp] theorem parameter_one (b : Bool) : parameter b 1=1 := reparam_one b

private theorem turn_coe (t : unitInterval) : angleEquiv ((t.val : ℝ) : AddCircle (1:ℝ)) = turn t := by
  simp [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,turn]

private theorem turn_surjective : Surjective turn := by
  intro z
  let q := AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)
  let t : unitInterval := ⟨q.val,q.property.1,by simpa using q.property.2.le⟩
  refine ⟨t,(turn_coe t).symm.trans ?_⟩
  exact (congrArg angleEquiv (AddCircle.coe_equivIco (a:=(0:ℝ)))).trans (angleEquiv.apply_symm_apply z)

private theorem descend (A : C(unitInterval,ℝ)) (ends : A 0=A 1) :
    ∃ B : C(Circle,ℝ), ∀ t, B (turn t)=A t := by
  have surj : Surjective turn.toContinuousMap := turn_surjective
  have quot := IsQuotientMap.of_surjective_continuous surj turn.continuous
  let pick := fun z : Circle => AddCircle.equivIco (1:ℝ) 0 (angleEquiv.symm z)
  let time := fun z : Circle => (⟨(pick z).val,(pick z).property.1,by simpa using (pick z).property.2.le⟩ : unitInterval)
  have pre (t : unitInterval) (ht : t ≠ 1) : time (turn t)=t := by
    apply Subtype.ext
    change (AddCircle.equivIco 1 0 (angleEquiv.symm (turn t))).val=t.val
    rw [←turn_coe,Homeomorph.symm_apply_apply]
    apply AddCircle.equivIco_coe_of_mem
    exact ⟨t.property.1,by simpa using lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))⟩
  have rep (t : unitInterval) : A t = A (time (turn t)) := by
    by_cases ht : t=1
    · subst t
      rw [show turn 1=turn 0 from turn.target.trans turn.source.symm,pre 0 zero_ne_one]
      exact ends.symm
    · rw [pre t ht]
  have fac : Function.FactorsThrough A turn.toContinuousMap := fun {s t} eqn =>
    (rep s).trans ((congrArg (fun z => A (time z)) eqn).trans (rep t).symm)
  exact ⟨quot.lift A fac,fun t => DFunLike.congr_fun (quot.lift_comp A fac) t⟩

def degree (F : C(Circle,Circle)) : ℤ := (winding (F 1) (onLoops F 1 (toLoop (.mk turn)))).toAdd

private theorem has_phase (F : C(Circle,Circle)) :
    ∃ B : C(Circle,ℝ), ∀ z, F z = Circle.exp (2*Real.pi*B z) * z^degree F := by
  let γ := (turn.map F.continuous).map angleEquiv.symm.continuous
  let cov := (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap
  let a := (AddCircle.equivIco (1:ℝ) 0 (γ 0)).val
  have ha : γ.toContinuousMap 0=(a : AddCircle (1:ℝ)) := AddCircle.coe_equivIco.symm
  let L := cov.liftPath γ.toContinuousMap a ha
  have lifts : (fun x : ℝ => (x : AddCircle (1:ℝ))) ∘ L = γ := cov.liftPath_lifts γ.toContinuousMap a ha
  have deg : (degree F:ℝ) = L 1 - L 0 := by
    change (AddCircle.windingNumber (.of (.mk γ)):ℝ)=_
    simpa using AddCircle.windingNumber_eq_div γ L lifts
  let A : C(unitInterval,ℝ) := ⟨fun t => L t - (degree F : ℝ)*t.val,by fun_prop⟩
  have ends : A 0=A 1 := by change L 0-(degree F:ℝ)*0=L 1-(degree F:ℝ)*1; linarith
  obtain ⟨B,hB⟩ := descend A ends
  refine ⟨B,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := turn_surjective z
  have lifted : Circle.exp (2*Real.pi*L t)=F (turn t) := by
    have := congrArg angleEquiv (congrFun lifts t)
    simpa [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,γ] using this
  rw [←lifted,hB]
  change _ = Circle.exp (2*Real.pi*(L t-(degree F:ℝ)*t.val)) * (Circle.exp (2*Real.pi*t.val))^(degree F)
  rw [←Circle.exp_intCast_mul,←Circle.exp_add]
  congr 1; ring

private theorem sign (F : C(Circle,Circle)) (onto : Surjective (onLoops F 1)) :
    degree F=1 ∨ degree F= -1 := by
  let W := ((winding (F 1)).toMonoidHom.comp (onLoops F 1)).comp (winding 1).symm.toMonoidHom
  have surj : Surjective W := (winding _).surjective.comp (onto.comp (winding _).symm.surjective)
  obtain ⟨a,ha⟩ := surj (.ofAdd 1)
  have val : (W (.ofAdd 1)).toAdd=degree F := by
    change (winding _ (onLoops F 1 ((winding 1).symm (.ofAdd 1)))).toAdd=_
    rw [←winding_turn,MulEquiv.symm_apply_apply]
    rfl
  have hA : W a = W (.ofAdd 1) ^ a.toAdd := by
    rw [←map_zpow]
    apply congrArg W
    exact Multiplicative.toAdd.injective (by change a.toAdd=a.toAdd • (1:ℤ); simp)
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=a.toAdd)
  have h := congrArg Multiplicative.toAdd (hA.symm.trans ha)
  simpa [←val,mul_comm] using h

theorem of_loops (F : C(Circle,Circle)) (onto : Surjective (onLoops F 1)) :
    ∃ b : Bool, Nonempty ((ContinuousMap.id Circle).Homotopy (F.comp (parameter b))) := by
  obtain ⟨B,hB⟩ := has_phase F
  obtain ⟨b,h⟩ : ∃ b : Bool, ∀ z : Circle, parameter b z ^ degree F = z := by
    rcases sign F onto with pos|neg
    · exact ⟨false,fun z => by change z^(degree F)=z; simp [pos]⟩
    · exact ⟨true,fun z => by change z⁻¹^(degree F)=z; simp [neg]⟩
  refine ⟨b,⟨{toFun := fun p => Circle.exp (p.1.val*(2*Real.pi*B (parameter b p.2))) * p.2
              continuous_toFun := by fun_prop
              map_zero_left := by intro z; simp
              map_one_left := by intro z; change Circle.exp (1*(2*Real.pi*B (parameter b z))) * z=F (parameter b z); rw [one_mul,hB,h] }⟩⟩

theorem loops_surjective (F : C(Circle,Circle)) (onto : Surjective (Seed.hOne F)) :
    Surjective (onLoops F 1) := by
  let u := hurewiczHomologyAddEquiv (X:=TopCat.of Circle) (1:Circle)
  let v := hurewiczHomologyAddEquiv (X:=TopCat.of Circle) (F 1)
  let χ := (MulEquiv.inv' (FundamentalGroup Circle (F 1))).trans (winding (F 1))
  intro b
  obtain ⟨h,he⟩ := onto (v (.ofMul (Group.Abelianization.of b.unop)))
  obtain ⟨a,ha⟩ := u.surjective h
  obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective a.toMul
  have ca : Additive.ofMul (Group.Abelianization.of x)=a := congrArg Additive.ofMul hx
  have nat := homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom F) (x:=(1:Circle)) (.ofMul (Group.Abelianization.of x))
  have ab := v.injective (nat.symm.trans ((congrArg (Seed.hOne F) ((congrArg u ca).trans ha)).trans he))
  have same := congrArg (fun w => Group.Abelianization.lift χ.toMonoidHom w.toMul) ab
  refine ⟨.op x,MulOpposite.unop_injective (χ.injective ?_)⟩
  change Group.Abelianization.lift χ.toMonoidHom
    (Group.Abelianization.map (FundamentalGroup.map F 1) (Group.Abelianization.of x)) =
    Group.Abelianization.lift χ.toMonoidHom (Group.Abelianization.of b.unop) at same
  change χ.toMonoidHom ((FundamentalGroup.map F 1) x) = χ.toMonoidHom b.unop
  simpa only [Group.Abelianization.map_of,Group.Abelianization.lift_apply_of] using same

/-- Surjectivity on integral singular H₁ chooses a smooth identity or inversion
of the actual parameter circle with positive free angular class. -/
theorem of_homology (F : C(Circle,Circle)) (onto : Surjective (Seed.hOne F)) :
    ∃ b : Bool, Nonempty ((ContinuousMap.id Circle).Homotopy (F.comp (parameter b))) :=
  of_loops F (loops_surjective F onto)

end EmbeddedSurfaces.Geometry.CircleSlope
#print axioms EmbeddedSurfaces.Geometry.CircleSlope.of_loops

#print axioms EmbeddedSurfaces.Geometry.CircleSlope.of_homology
