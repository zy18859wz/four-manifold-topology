import VIIIKnotReflection

/-! The positive character on a covered closed knot calibrates an unsigned
long presentation. Reflecting the actual normal plane switches the sign. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.LongReflection
open Rim RimIncidence Cutoff Group.Abelianization
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
variable {K : ClassicalKnot} (P : MeridianCover K.val o₁ o₃)
local notation "Y" => OpenComplement K.val

private def value {x : Y} (a : Path x x) :=
  P.inCoordinates (P.atPoint x) (toLoop (.mk a))

private theorem value_reverse {x y : Y} (a : Path x x) (b : Path y y)
    (h : ∀ t,b t = a.symm t) : value P b=(value P a)⁻¹ := by
  have eqp : y=x := b.source.symm.trans ((h 0).trans a.symm.source)
  subst y
  have eqn : b=a.symm := Path.ext (funext h)
  rw [eqn]
  change P.inCoordinates (P.atPoint x) ((toLoop (.mk a))⁻¹)=_
  rw [map_inv]
  rfl

private theorem projected {k : LongArc} (s : Cutoff k) (E : OpenComplement k.arc ≃ₜ Y) :
    P.inCoordinates (sliceBaseChange s P E) (meridian s.normalCircle 1) =
    value P (turn.map ((E : C(_, _)).comp s.normalCircle).continuous) := by
  rw [show meridian s.normalCircle 1 =
    onLoops s.normalCircle 1 (toLoop (.mk turn)) by
      unfold meridian; rw [←winding_turn,MulEquiv.symm_apply_apply]]
  rfl

private theorem reflected_value {k : LongArc} (s : Cutoff k) (E : OpenComplement k.arc ≃ₜ Y) :
    P.inCoordinates (sliceBaseChange (cutoff s) P ((exterior k).trans E)) (meridian (cutoff s).normalCircle 1) =
      (P.inCoordinates (sliceBaseChange s P E) (meridian s.normalCircle 1))⁻¹ := by
  rw [projected,projected]
  apply value_reverse
  intro t
  change E (exterior k ((cutoff s).normalCircle (turn t)))=E (s.normalCircle (turn.symm t))
  rw [reflected_circle]
  congr 2
  change (Circle.exp (2*Real.pi*t.val))⁻¹=Circle.exp (2*Real.pi*(1-t.val))
  rw [←Circle.exp_neg, show 2*Real.pi*(1-t.val)=2*Real.pi + -(2*Real.pi*t.val) by ring]
  simp

private theorem unit_of_onto {G : Type} [Group G] (e : Group.Abelianization G ≃* Zc)
    (m : G) (positive : e (of m)=.ofAdd 1) (χ : G →* Zc) (onto : Surjective χ) :
    χ m=.ofAdd 1 ∨ χ m=.ofAdd (-1) := by
  let φ := (Group.Abelianization.lift χ).comp e.symm.toMonoidHom
  obtain ⟨a,ha⟩:=onto (.ofAdd 1)
  have k : φ (e (of a))=.ofAdd 1 := by simpa [φ] using ha
  have k₁ : φ (.ofAdd 1)=χ m := by rw [←positive]; simp [φ]
  have deg := MonoidHom.apply_mint Zc φ (e (of a))
  rw [k,k₁] at deg
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by
    simpa [mul_comm] using congrArg Multiplicative.toAdd deg.symm :
    (χ m).toAdd * (e (of a)).toAdd=1)

private theorem signs {k : LongArc} {s : Cutoff k} (T : FramedTube s) (E : OpenComplement k.arc ≃ₜ Y) :
    let χ:=P.inCoordinates (sliceBaseChange s P E)
    χ (meridian s.normalCircle 1)=.ofAdd 1 ∨ χ (meridian s.normalCircle 1)=.ofAdd (-1) := by
  intro χ
  apply unit_of_onto (KnotAbelianization.centerEquiv T) _ (KnotAbelianization.center_positive T) χ
  intro n
  let e:=sliceBaseChange s P E
  refine ⟨e (P.traversalMarking.meridian^n.toAdd),?_⟩
  change P.traversalMarking.character (e.symm (e _))=n
  rw [e.symm_apply_apply, map_zpow, P.traversalMarking.positive]
  apply Multiplicative.toAdd.injective
  change n.toAdd • (1:ℤ)=n.toAdd
  simp

/-- Reflection commutes with the actual inverse stereographic map.
Thus the ambient change of representative is the same in both sign cases. -/
theorem exterior_square {K₀ : ClassicalKnot} (F : FramedPresentation K₀) :
    let G:=frame F
    presentedComplement G.arc K₀ G.puncturePoint G.sourceAxes G.ambientAxes G.image_eq =
      (exterior F.arc).trans
        (presentedComplement F.arc K₀ F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq) := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  rfl

/-- A signed framed presentation with the precise original ambient change
and pointwise parametrization in the chosen punctured axes. -/
theorem signed_parameter {J : Covered o₁ o₃} {K₀ : ClassicalKnot} (F : FramedPresentation K₀)
    (exactParam : ∀ t,F.arc.arc t=puncturedKnot K₀ F.puncturePoint F.sourceAxes F.ambientAxes t)
    (change : OpenComplement K₀.val ≃ₜ OpenComplement J.knot.val) :
    ∃ G : FramedPresentation K₀,
      (∀ t,G.arc.arc t=puncturedKnot K₀ G.puncturePoint G.sourceAxes G.ambientAxes t) ∧
      let E:=(presentedComplement G.arc K₀ G.puncturePoint G.sourceAxes G.ambientAxes G.image_eq).trans change
      J.cover.inCoordinates (sliceBaseChange G.cutoff J.cover E) (meridian G.cutoff.normalCircle 1)=.ofAdd 1 := by
  let E := (presentedComplement F.arc K₀ F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq).trans change
  rcases signs J.cover F.tube E with pos|neg
  · exact ⟨F,exactParam,pos⟩
  · refine ⟨frame F,fun t => congrArg flip (exactParam t),?_⟩
    simp only [exterior_square]
    exact (reflected_value J.cover F.cutoff E).trans ((congrArg Inv.inv neg).trans (by decide))

/-- Either the original long presentation or its genuine geometric reflection
has positive meridional degree for the given closed-knot cover. -/
theorem calibrate (J : Covered o₁ o₃) {K₀ : ClassicalKnot} (F : FramedPresentation K₀)
    (change : OpenComplement K₀.val ≃ₜ OpenComplement J.knot.val) :
    ∃ M : OrientedLongModel J,M.representative=K₀ := by
  let E := (presentedComplement F.arc K₀ F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq).trans change
  rcases signs J.cover F.tube E with pos|neg
  · exact ⟨⟨K₀,F,change,pos⟩,rfl⟩
  · let G:=frame F
    let newE := (exterior F.arc).trans E
    let c := presentedComplement G.arc K₀ G.puncturePoint G.sourceAxes G.ambientAxes G.image_eq
    let change' := c.symm.trans newE
    have eqn : c.trans change' = newE := Homeomorph.ext fun x => congrArg newE (c.symm_apply_apply x)
    refine ⟨⟨K₀,G,change',?_⟩,rfl⟩
    change J.cover.inCoordinates (sliceBaseChange G.cutoff J.cover (c.trans change')) _=_
    rw [eqn]
    exact (reflected_value J.cover F.cutoff E).trans ((congrArg Inv.inv neg).trans (by decide))

end EmbeddedSurfaces.Geometry.KnotChoice.LongReflection
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongReflection.calibrate
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongReflection.exterior_square
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongReflection.signed_parameter
