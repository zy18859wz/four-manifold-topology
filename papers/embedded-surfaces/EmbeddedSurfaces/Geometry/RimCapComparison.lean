import EmbeddedSurfaces.Geometry.RimRadial
import EmbeddedSurfaces.Geometry.RimTubeTwist
import EmbeddedSurfaces.Geometry.RimKnot

/-! The cap-path step of the oriented framed-longitude comparison.
The null test is made in the complement of the old straight line.
The conclusion is in the actual knotted slice complement. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.CapComparison
open RimIncidence FramedTube
variable {k : LongArc} (s : Cutoff k)

/-- Inclusion of the outer shell in the straight-line complement detects
the trivial class at every basepoint. The same normal direction map works
in both spaces. -/
theorem shell_faithful (x : RimShell.Shell s.radius) :
    Injective (onLoops (RimShell.intoStraight s.radius) x) := by
  let j := RimShell.intoStraight s.radius
  let angle := (RimShell.direction 0).comp (RimShell.straightEquiv.symm : C(RimShell.Straight,RimShell.Shell 0))
  intro a b hab
  apply (loopEquiv s.shellCore.symm x).injective
  change onLoops (angle.comp j) x a = onLoops (angle.comp j) x b
  simp only [onLoops_comp]
  exact congrArg (onLoops angle _) hab

variable (z : Circle)
local notation "A" => s.rimCircle (-s.d) z
local notation "B" => s.rimCircle s.d z
local notation "j" => RimShell.intoStraight s.radius
local notation "out" => FramedTube.outsideCrossing (s:=s) z

/-- If the cap parallel closes the original straight normal parallel with
zero class, then the cap is the inverse old shell crossing relative to
both endpoints, already in the overlap. -/
theorem cap_eq_reverse (c : Path B A)
    (zero : toLoop (.mk ((c.map (j).continuous).trans (s.oldCrossingParallel z))) = 1) :
    Path.Homotopic.Quotient.mk c = (Path.Homotopic.Quotient.mk out).symm := by
  let a : Arrow B A := .mk c
  let b : Arrow A B := .mk out
  have radial : Path.Homotopic.Quotient.mk (s.oldCrossingParallel z) =
      Path.Homotopic.Quotient.mk ((out).map (j).continuous) :=
    Path.Homotopic.Quotient.eq.mpr ⟨s.pushOldToShell z⟩
  have mapped := congrArg (toPathClass (x:=j B)) zero
  simp only [toPathClass_toLoop,toPathClass_one,Path.Homotopic.Quotient.mk_trans] at mapped
  rw [radial] at mapped
  have null : toLoop (a ▷ b)=1 := by
    apply shell_faithful s B
    rw [map_one]
    apply toPathClass_injective
    change (a ▷ b).map j = .refl _
    simpa only [a,b,map_trans,Path.Homotopic.Quotient.mk_map] using mapped
  have e := congrArg (toPathClass (x:=B)) null
  change a ▷ b = .refl _ at e
  have eqn := congrArg (fun y : Arrow B B => y ▷ b.symm) e
  simpa [Path.Homotopic.Quotient.trans_assoc] using eqn

/-- Push the closing path in the positive normal direction. At full bending
its interior lies beyond the whole cutoff box. The endpoints remain the
endpoints of the actual new parallel. -/
private def radius (t u : unitInterval) : ℝ := s.d + u.val * t.val * (1-t.val)

private theorem radius_ge (t u : unitInterval) : s.d ≤ radius s t u :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg u.property.1 t.property.1) (sub_nonneg.mpr t.property.2))

def bowed (u : unitInterval) : Path B A where
  toFun t := ⟨((((out).symm t).val).1, radius s t u • (z:ℂ)),
    smul_ne_zero (s.hd.trans_le (radius_ge s t u)).ne' z.coe_ne_zero, by
      refine s.hr.trans_le ?_
      change s.d ≤ max _ ‖radius s t u • (z:ℂ)‖
      have hnorm : ‖radius s t u • (z : ℂ)‖ = radius s t u := by
        rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_pos (s.hd.trans_le (radius_ge s t u))]
      rw [hnorm]
      exact (radius_ge s t u).trans (le_max_right _ _)⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold radius; fun_prop
  source' := by
    apply Subtype.ext
    apply Prod.ext
    · change ((out).symm 0).val.1 = (B).val.1
      rw [(out).symm.source]
    · change radius s 0 u • (z:ℂ)=s.d • (z:ℂ)
      simp [radius]
  target' := by
    apply Subtype.ext
    apply Prod.ext
    · change ((out).symm 1).val.1 = (A).val.1
      rw [(out).symm.target]
    · change radius s 1 u • (z:ℂ)=s.d • (z:ℂ)
      simp [radius]

theorem bowed_outside {t : unitInterval} (ht : 0<t.val) (ht' : t.val<1) :
    s.d < ‖(bowed s z 1 t).val‖ := by
  have rad : s.d < radius s t 1 := by
    change s.d < s.d + 1 * t.val * (1-t.val)
    rw [one_mul]
    exact lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr ht'))
  apply rad.trans_le
  change radius s t 1 ≤ max _ ‖radius s t 1 • (z : ℂ)‖
  simp only [norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one,abs_of_pos (s.hd.trans rad)]
  exact le_max_right _ _

def bowHomotopy : (out).symm.Homotopy (bowed s z 1) where
  toFun p := bowed s z p.1 p.2
  continuous_toFun := by apply Continuous.subtype_mk; dsimp [bowed,radius]; fun_prop
  map_zero_left t := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change radius s t 0 • (z:ℂ)=s.d • (z:ℂ)
      simp [radius]
  map_one_left _ := rfl
  prop' u t ht := by
    rcases ht with rfl | h
    · simp
    · obtain rfl : t=1 := h
      simp


variable {s} (T : FramedTube s)

/-- The oriented cap followed by the increasing framed long-arc parallel
has the computed longitude, based at the positive end. -/
theorem capped_longitude (c : Path B A)
    (zero : toLoop (.mk ((c.map (j).continuous).trans (s.oldCrossingParallel z))) = 1) :
    toLoop (.mk ((c.map s.shellInclusion.continuous).trans (T.newCrossing z))) = T.framedLongitude z := by
  apply toPathClass_injective
  simp only [framedLongitude,toPathClass_toLoop,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  have e := congrArg (fun w : Arrow B A => w.map s.shellInclusion) (cap_eq_reverse s z c zero)
  apply congrArg (fun w : Arrow _ _ => w ▷ .mk (T.newCrossing z))
  simpa only [oldCrossing, ← Path.Homotopic.Quotient.mk_map,map_rev] using e

/-- A specific exterior return path, beyond the cutoff box except at the ends,
gives the actual oriented longitude without any assumption on an old cap. -/
theorem bowed_longitude :
    toLoop (.mk (((bowed s z 1).map s.shellInclusion.continuous).trans (T.newCrossing z))) =
      T.framedLongitude z := by
  have h : Path.Homotopic.Quotient.mk (bowed s z 1) =
      Path.Homotopic.Quotient.mk (out).symm := Path.Homotopic.Quotient.eq.mpr ⟨(bowHomotopy s z).symm⟩
  have m := congrArg (fun w : Arrow B A => w.map s.shellInclusion) h
  apply toPathClass_injective
  simp only [framedLongitude,toPathClass_toLoop,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  apply congrArg (fun w : Arrow _ _ => w ▷ .mk (T.newCrossing z))
  simpa only [oldCrossing,Path.Homotopic.Quotient.mk_symm,← Path.Homotopic.Quotient.mk_map,map_rev] using m

/-- In a presented classical knot complement, the bounded outward cap followed
by the normalized long-arc parallel has zero integral character. The sign
hypothesis concerns the actual image of the increasing end-circle meridian. -/
theorem normalized_classical (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (image_eq : range k.arc = range (puncturedKnot K p L J))
    (χ : Loops (OpenComplement K.val) ((presentedComplement k K p L J image_eq) (endCircle s 1)) →* Zc)
    (hm : χ (onLoops (presentedComplement k K p L J image_eq : C(OpenComplement k.arc, OpenComplement K.val)) _
      (meridian (endCircle s) 1)) = .ofAdd 1) :
    let e := (presentedComplement k K p L J image_eq : C(OpenComplement k.arc, OpenComplement K.val))
    let N := T.normalizedTube (χ.comp (onLoops e (endCircle s 1)))
    χ (onLoops e _ (toLoop (.mk (((bowed s 1 1).map s.shellInclusion.continuous).trans
      (N.newCrossing 1))))) = 1 := by
  dsimp only
  rw [bowed_longitude]
  let e : C(OpenComplement k.arc, OpenComplement K.val) := presentedComplement k K p L J image_eq
  exact T.normalized_longitude (χ.comp (onLoops e (endCircle s 1))) hm

end EmbeddedSurfaces.Geometry.Rim.CapComparison
#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.shell_faithful
#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.cap_eq_reverse
#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.capped_longitude

#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.bowed_outside
#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.bowHomotopy
#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.bowed_longitude

#print axioms EmbeddedSurfaces.Geometry.Rim.CapComparison.normalized_classical
