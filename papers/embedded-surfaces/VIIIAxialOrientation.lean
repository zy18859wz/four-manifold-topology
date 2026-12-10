import VIIIPalaisLong
import Batteries.Tactic.OpenPrivate

/-! Orient the punctured source before thickening. Reversing the real
axes in the parameter and the slice retains the actual same closed knot. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection
open KnotClosure PalaisArc FatLong Rim RimIncidence OrientedCap KnotChartSign Rim.Cutoff
open private inverseChart from VIIIKnotTailChart
open private fat_regular knot_regular from VIIIPalaisLong
open private signs reflected_value from VIIIKnotSigned

/-- The entire increasing real parameter of this long chart agrees with
an ordered positive coordinate chart for the given orientation of the
actual closed source circle. -/
def Increasing (p : S₁) (L : Euclid 1 ≃L[ℝ] ℝ) (o : Orientation 1 S₁) : Prop :=
  ∃ u : C(Line,S₁), PositiveChart o u ∧ range u={p}ᶜ ∧
    StrictMono (fun t : ℝ=>(puncture p L) (u ![t]))

private abbrev evalLine := Homeomorph.funUnique (Fin 1) ℝ
private def chart (p : S₁) (L : Euclid 1≃L[ℝ]ℝ) : C(Line,S₁) :=
  (inverseChart p L).comp (evalLine : C(Line,ℝ))

private theorem images (p : S₁) (L : Euclid 1≃L[ℝ]ℝ) : range (chart p L)={p}ᶜ := by
  change range ((puncture p L).symm ∘ evalLine)={p}ᶜ
  rw [range_comp,evalLine.surjective.range_eq,←puncture_target p L]
  exact (puncture p L).symm.image_source_eq_target.trans (puncture_source p L)

private def reverse : Slice ≃L[ℝ] Slice :=
  (ContinuousLinearEquiv.neg ℝ : ℝ≃L[ℝ]ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

private theorem align (W : ClassicalKnot) (p : S₁) (L : Euclid 1≃L[ℝ]ℝ) (J : Euclid 3≃L[ℝ]Slice)
    (o : Orientation 1 S₁) (ends : ∀t,1≤|t| → puncturedKnot W p L J t=straight t) :
    ∃ (B : Euclid 1≃L[ℝ]ℝ) (A : Euclid 3≃L[ℝ]Slice),Increasing p B o ∧
      ∀t,1≤|t| → puncturedKnot W p B A t=straight t := by
  have emb : IsOpenEmbedding (chart p L) := ((puncture p L).symm.isOpenEmbedding (puncture_target ..)).comp evalLine.isOpenEmbedding
  rcases Tangent.positive o (chart p L) emb with pos|pos
  · refine ⟨L,J,⟨chart p L,pos,images p L,?_⟩,ends⟩
    intro a b ab
    simpa [chart,inverseChart,evalLine] using ab
  · let neg : ℝ≃L[ℝ]ℝ:=ContinuousLinearEquiv.neg ℝ
    refine ⟨L.trans neg,J.trans reverse,⟨(chart p L).comp (reverseLine:C(Line,Line)),pos,?_,?_⟩,?_⟩
    · change range (chart p L ∘ reverseLine)={p}ᶜ
      rw [range_comp,reverseLine.surjective.range_eq,image_univ,images]
    · intro a b ab
      change -((puncture p L) ((puncture p L).symm (-a))) < -((puncture p L) ((puncture p L).symm (-b)))
      rwa [(puncture p L).right_inv (by simp),(puncture p L).right_inv (by simp),neg_neg,neg_neg]
    · intro t ht
      change reverse (puncturedKnot W p L J (-t))=_
      rw [ends (-t) (by simpa using ht)]
      exact Prod.ext (neg_neg _) rfl

theorem presentation (disks : Disks) (o : Orientation 1 S₁) (K : ClassicalKnot) :
    ∃ (W : ClassicalKnot) (h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃) (P : FramedPresentation W),
      (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧ (∀ x,h (K.val x)=W.val x) ∧
      Increasing P.puncturePoint P.sourceAxes o ∧
      ∀ t,P.arc.arc t=puncturedKnot W P.puncturePoint P.sourceAxes P.ambientAxes t := by
  let p : S₁:=⟨EuclideanSpace.single (0:Fin 2) 1,by simp [EuclideanSpace.single]⟩
  let q : S₃:=⟨EuclideanSpace.single (0:Fin 4) 1,by simp [EuclideanSpace.single]⟩
  let L₀ : Euclid 1≃L[ℝ]ℝ:=ContinuousLinearEquiv.ofFinrankEq (by simp)
  let J₀ : Euclid 3≃L[ℝ]Slice:=ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,Complex.finrank_real_complex])
  obtain ⟨W,h,X,Y,hom,pair,_,tails⟩:=standardized (germs_of_disks disks) K p q L₀ J₀
  obtain ⟨L,J,⟨u,pos,img,incr⟩,ends⟩:=align W p X Y o tails
  obtain ⟨sm,inj,nz⟩:=knot_regular W p L J
  obtain ⟨T⟩:=fat_regular sm inj nz ends
  obtain ⟨B,D,A,mono,on_axis⟩:=cylinder T
  have agree (t : ℝ) : (axis B).arc t=puncturedKnot W p (L.trans D) (J.trans A) t:=on_axis t
  let P:=FatLong.presentation B p (L.trans D) (J.trans A) (congrArg range (funext agree))
  exact ⟨W,h,P,hom,pair,⟨u,pos,img,mono.comp incr⟩,agree⟩

theorem signed {o₁ : Orientation 1 S₁} {o₃ : Orientation 3 S₃} (disks : Disks) (J : Covered o₁ o₃) :
    ∃ (W : ClassicalKnot) (h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃) (F : FramedPresentation W)
      (pair : ∀ x,h (J.knot.val x)=W.val x), (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧
      Increasing F.puncturePoint F.sourceAxes o₁ ∧
      (∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t) ∧
      let change:=(complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
      let E:=(presentedComplement F.arc W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq).trans change
      J.cover.inCoordinates (sliceBaseChange F.cutoff J.cover E) (meridian F.cutoff.normalCircle 1)=.ofAdd 1 := by
  obtain ⟨W,h,F,hom,pair,pos,axis⟩:=presentation disks o₁ J.knot
  let change:=(complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
  let E:=(presentedComplement F.arc W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq).trans change
  rcases signs J.cover F.tube E with s|s
  · exact ⟨W,h,F,pair,hom,pos,axis,s⟩
  · refine ⟨W,h,LongReflection.frame F,pair,hom,pos,fun t=>congrArg LongReflection.flip (axis t),?_⟩
    simp only [LongReflection.exterior_square]
    exact (reflected_value J.cover F.cutoff E).trans ((congrArg Inv.inv s).trans (by decide))

end EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection.presentation
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SourceDirection.signed
