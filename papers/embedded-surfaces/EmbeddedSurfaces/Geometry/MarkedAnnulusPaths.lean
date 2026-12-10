import EmbeddedSurfaces.Geometry.SeedVerticalSourceCore

/-! Correcting a crossing in a marked closed annulus. All corrections run
along its lower boundary, leaving the upper access and transverse segment
fixed. A signed core is compared using only its angular coordinate. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
open RimIncidence Rim.Cutoff Rim.RoofStep
abbrev Cylinder := Circle × unitInterval
abbrev upper : Cylinder := (1,1)
abbrev lower : Cylinder := (1,0)
def edgeAt (h : unitInterval) : C(Circle,Cylinder) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ h)
abbrev angular : C(Cylinder,Circle) := ContinuousMap.fst

/-- The interval coordinate contributes no based loops. -/
theorem projected_loop {x : Cylinder} (p : Path x x) :
    Path.Homotopic ((p.map angular.continuous).map (edgeAt x.2).continuous) p := by
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  apply Path.Homotopic.Quotient.eq.mp
  apply (congrArg toPathClass (a₁:=toLoop _) (a₂:=toLoop _) ?_ : _)
  apply (product x.1 x.2).injective
  exact Prod.ext rfl (Subsingleton.elim ..)

/-- For a path with the right endpoints, its discrepancy from the reference
is represented *on the terminal boundary circle*. -/
def endCorrection {x y : Cylinder} (p reference : Path x y) : Path y y :=
  (((p.symm.trans reference).map angular.continuous).map (edgeAt y.2).continuous)

theorem endCorrection_height {x y : Cylinder} (p ref : Path x y) (t : unitInterval) :
    (endCorrection p ref t).2 = y.2 := rfl

theorem correct_end {x y : Cylinder} (p ref : Path x y) :
    Path.Homotopic (p.trans (endCorrection p ref)) ref := by
  apply Path.Homotopic.Quotient.eq.mp
  have e := Path.Homotopic.Quotient.eq.mpr (projected_loop (p.symm.trans ref))
  change Path.Homotopic.Quotient.mk (endCorrection p ref)=_ at e
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm] at e ⊢
  rw [e]
  simp

/-- For any proposed single crossing, alter only the outgoing tail, keeping
it in the specified exterior of the cutoff. The result agrees with the
reference relative to both endpoints, allowing arbitrary initial winding. -/
theorem correct_crossing {e f : Cylinder} (a : Path upper e) (c : Path e f) (b : Path f lower)
    (ref : Path upper lower) (outside : Set Cylinder)
    (hb : ∀ t, b t ∈ outside) (edge : ∀ z : Circle, (z,0) ∈ outside) :
    ∃ tail : Path f lower, (∀ t, tail t ∈ outside) ∧ (a.trans (c.trans tail)).Homotopic ref := by
  let p := a.trans (c.trans b)
  let δ := endCorrection p ref
  refine ⟨b.trans δ,?_,?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hb _
    · exact edge _
  · apply Path.Homotopic.Quotient.eq.mp
    have h := Path.Homotopic.Quotient.eq.mpr (correct_end p ref)
    simpa only [p,δ,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.trans_assoc] using h

/-- In the closed cylinder all choices of upper access to the oriented
core give the same based class. -/
theorem independent_access {x y : Cylinder} (a b : Path x y) (w : Loops Cylinder y) :
    rebase a w = rebase b w := by
  let u := toLoop (.mk (a.trans b.symm))
  have conj : rebase a w = u*(rebase b w)*u⁻¹ := by
    apply toPathClass_injective
    change .mk a ▷ toPathClass w ▷ (.mk a : Arrow _ _).symm =
      (toPathClass u ▷ (.mk b ▷ toPathClass w ▷ (.mk b : Arrow _ _).symm)) ▷ (toPathClass u).symm
    simp [u,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  rw [conj]
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  apply (product x.1 x.2).injective
  apply Prod.ext _ (Subsingleton.elim ..)
  apply (winding x.1).injective
  change winding x.1 (onLoops angular x (u * rebase b w * u⁻¹)) = _
  simp only [map_mul,map_inv]
  rw [mul_comm ((winding x.1) (onLoops angular x u)),mul_assoc,mul_inv_cancel,mul_one]
  rfl

/-- A free homotopy of the angular projection to the positive parametrization
fixes the based class in the cylinder for *any* access. -/
theorem based_core (core : C(Circle,Cylinder))
    (angularDegree : (ContinuousMap.id Circle).Homotopy (angular.comp core))
    (a : Path upper (core 1)) :
    rebase a (onLoops core 1 (toLoop (.mk turn))) =
      onLoops (edgeAt 1) 1 (toLoop (.mk turn)) := by
  let height : (ContinuousMap.const Circle (1:unitInterval)).Homotopy
      ((ContinuousMap.snd : C(Cylinder,unitInterval)).comp core) := {
    toFun := fun p => Icc.convexComb 1 (core p.2).2 p.1
    continuous_toFun := by
      apply Continuous.subtype_mk
      change Continuous (fun p : unitInterval × Circle => (1-p.1.val)*1+p.1.val*(core p.2).2.val)
      fun_prop
    map_zero_left := fun z => Icc.convexComb_zero _ _
    map_one_left := fun z => Icc.convexComb_one _ _ }
  let H : (edgeAt 1).Homotopy core := angularDegree.prodMk height
  let p := H.evalAt 1
  rw [independent_access a p]
  have t := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H turn)
  simp only [Path.Homotopic.Quotient.mk_trans] at t
  apply toPathClass_injective
  change .mk p ▷ .mk (turn.map core.continuous) ▷ (.mk p : Arrow _ _).symm =
    .mk (turn.map (edgeAt 1).continuous)
  rw [←Path.Homotopic.Quotient.trans_assoc]
  rw [show (.mk p : Arrow _ _) ▷ .mk (turn.map core.continuous) =
    .mk (turn.map (edgeAt 1).continuous) ▷ (.mk p : Arrow _ _) from t.symm]
  simp

end EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
#print axioms EmbeddedSurfaces.Geometry.MarkedAnnulusPaths.correct_crossing
#print axioms EmbeddedSurfaces.Geometry.MarkedAnnulusPaths.based_core
