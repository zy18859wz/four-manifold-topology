import SeifertHyperbolicSupply
import ForeignVolumeSeed
import DiskSeedAlexander

/-! Transport the classical volume and Seifert supply to signed straight-ended
knot inputs, with the distinguished preliminary disk kept separate. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.KnotChoice
open Rim Rim.Cutoff RimIncidence KnotAbelianization Seed
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
local notation "Λ" => LaurentPolynomial ℤ

/-- Ordinary straight-ended peripheral model for a given positive covered knot.
Changing the representative before straightening is permitted. -/
structure OrientedLongModel (J : Covered o₁ o₃) where
  representative : ClassicalKnot
  frame : FramedPresentation representative
  change : OpenComplement representative.val ≃ₜ OpenComplement J.knot.val
  positive : let E := (presentedComplement frame.arc representative frame.puncturePoint frame.sourceAxes frame.ambientAxes frame.image_eq).trans change
    J.cover.inCoordinates (sliceBaseChange frame.cutoff J.cover E) (meridian frame.cutoff.normalCircle 1)=.ofAdd 1

def OrientedLongModel.exterior {J : Covered o₁ o₃} (m : OrientedLongModel J) :
    OpenComplement m.frame.arc.arc ≃ₜ OpenComplement J.knot.val :=
  (presentedComplement m.frame.arc m.representative m.frame.puncturePoint m.frame.sourceAxes m.frame.ambientAxes m.frame.image_eq).trans m.change

def OrientedLongModel.group {J : Covered o₁ o₃} (m : OrientedLongModel J) :
    EvenReflectKnot.localGroup m.frame.cutoff ≃* J.group :=
  (sliceBaseChange m.frame.cutoff J.cover m.exterior).symm.trans (J.cover.atPoint J.base)

structure HyperbolicGroupFacts (H : Type) [Group H] : Prop where
  torsionFree : IsMulTorsionFree H
  centralizers : ∀x:H,x≠1 → ∀y z:H,Commute y x → Commute z x → Commute y z
  nonsolvable : ¬Group.IsSolvable H

theorem OrientedLongModel.localFacts {J : Covered o₁ o₃} (m : OrientedLongModel J) (h : HyperbolicGroupFacts J.group) :
    EvenReflectKnot.LocalFacts m.frame.cutoff := by
  let e:=m.group
  letI:=h.torsionFree
  refine ⟨e.injective.isMulTorsionFree e.toMonoidHom,?_,?_⟩
  · intro x hx a b ha hb
    have h' : e x≠1:=by simpa using hx
    exact (commute_map_iff e.injective).mp (h.centralizers _ h' _ _ (ha.map e) (hb.map e))
  · intro hs
    letI:=hs
    exact h.nonsolvable (Group.isSolvable_of_surjective (f:=e.toMonoidHom) e.surjective)

structure FramedInput (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) where
  closedKnot : Covered o₁ o₃
  model : OrientedLongModel closedKnot
  longitudeInfinite : orderOf (longitude model.frame.tube)=0
  localGroups : EvenReflectKnot.LocalFacts model.frame.cutoff

def FramedInput.diskData {g : ℕ} (C : Fin g→FramedInput o₁ o₃) (i : Fin g) :
    DiskAssembly.SignedKnot (fun j=>(C j).model.frame.arc) (fun j=>(C j).model.frame.cutoff) i :=
  ⟨(C i).closedKnot.knot,o₁,o₃,(C i).closedKnot.cover,(C i).model.exterior,(C i).model.positive⟩

/-- Choose the sharp knot, one vertical knot and all the later knots.
The volume test enters on closed exteriors; the conclusions are on the
physical groups of the framed arcs. -/
theorem framed_supply (hyperbolic : ClassicalKnot→Prop) (vol : ClassicalKnot→ℝ)
    (isSeifert : Covered o₁ o₃→Seifert.Form→Prop)
    (existence : ∀ K,∃ V,isSeifert K V)
    (present : ∀ K V,isSeifert K V → Nonempty (K.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing))
    (friedl : ∀ K V,isSeifert K V → ¬Subsingleton K.cover.AlexanderModule →
      ∃ J W,hyperbolic J.knot ∧ isSeifert J W ∧ Seifert.SEquivalent W V)
    (kalfagianni : ∀ h:ℝ,∃ J V,hyperbolic J.knot ∧ h<vol J.knot ∧ isSeifert J V ∧ IsUnit (matrix V.pairing).det)
    (rigid : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
      Nonempty (A.group ≃* B.group) → vol A.knot=vol B.knot)
    (straight : ∀ A : Covered o₁ o₃,hyperbolic A.knot →
      ∃ m : OrientedLongModel A, OrientedCap.IncompressiblePeriphery m.representative)
    (facts : ∀ A : Covered o₁ o₃,hyperbolic A.knot → HyperbolicGroupFacts A.group)
    (coverDegree : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
      vol A.knot<vol B.knot → Nonempty (ForeignVolumeSeed.Comparison A.group B.group))
    (K : Covered o₁ o₃) :
    ∃ (sharp vert : FramedInput o₁ o₃) (later : ℕ→FramedInput o₁ o₃),
      Nonempty (sharp.closedKnot.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule) ∧
      Subsingleton vert.closedKnot.cover.AlexanderModule ∧
      (∀i,Subsingleton (later i).closedKnot.cover.AlexanderModule) ∧
      (∀i j,i≠j → ¬Nonempty (EvenReflectKnot.localGroup (later i).model.frame.cutoff ≃* EvenReflectKnot.localGroup (later j).model.frame.cutoff)) ∧
      ∀i,¬∃ f : EvenReflectKnot.localGroup vert.model.frame.cutoff→*EvenReflectKnot.localGroup (later i).model.frame.cutoff,Injective f := by
  classical
  obtain ⟨sharp,L,hs,eqv,hl,mono,distinct,_⟩:=prescribed_and_trivial hyperbolic vol isSeifert existence present
    friedl kalfagianni rigid K [] (by simp)
  let input (A : Covered o₁ o₃) (h : hyperbolic A.knot) : FramedInput o₁ o₃ :=
    let m:=(straight A h).choose
    ⟨A,m,m.frame.infinite (straight A h).choose_spec (preferred m.frame.tube),m.localFacts (facts A h)⟩
  let source:=input (L 0) (hl 0).1
  let target (n:ℕ):=input (L (n+1)) (hl (n+1)).1
  refine ⟨input sharp hs,source,target,eqv,(hl 0).2,fun i=>(hl (i+1)).2,?_,?_⟩
  · rintro i j ne ⟨e⟩
    exact distinct (i+1) (j+1) (by omega) ⟨(target i).model.group.symm.trans (e.trans (target j).model.group)⟩
  · rintro i ⟨f,inj⟩
    obtain ⟨test⟩:=coverDegree _ _ (hl 0).1 (hl (i+1)).1 (mono (Nat.zero_lt_succ i))
    let e:=source.model.group.symm
    let d:=(target i).model.group
    exact ForeignVolumeSeed.excludes test ⟨d.toMonoidHom.comp (f.comp e.toMonoidHom),d.injective.comp (inj.comp e.injective)⟩
end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.framed_supply
