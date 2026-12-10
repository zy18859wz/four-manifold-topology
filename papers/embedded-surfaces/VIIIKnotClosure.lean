import VIIIKnotTubeGerm
import VIIIKnotSigned
import EmbeddedSurfaces.Geometry.RimGlobalCoreParameter

/-! From smooth isotopy of ordinary parametrized knots and tubular germs to
the signed surgical marking. No assumption about linking a surgery circle
or about the cyclic cover appears in either differential-topology input. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap CategoryTheory OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
namespace EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure
open Rim RimIncidence Rim.Cutoff OrientedCap FatLong

abbrev S₁ := StandardSphere 1
abbrev S₃ := StandardSphere 3

/-- A smooth knot isotopy, extended over an open time line. -/
structure Isotopy where
  map : ℝ × S₁ → S₃
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 3) ∞ map
  embeddings : ∀ t ∈ Set.Icc (0:ℝ) 1, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun x=>map (t,x))

def Isotopy.start (F : Isotopy) : ClassicalKnot :=
  ⟨fun x=> F.map (0,x), F.embeddings 0 (by simp)⟩
def Isotopy.finish (F : Isotopy) : ClassicalKnot :=
  ⟨fun x=> F.map (1,x), F.embeddings 1 (by simp)⟩

/-- Only the endpoint of the ambient smooth isotopy and its homotopy
to the identity are used. This law concerns arbitrary knot isotopies. -/
def ExtendIsotopy : Prop := ∀ F : Isotopy,
    ∃ h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃,
      (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧
      ∀ x, h (F.start.val x)=F.finish.val x

/-- One-point compactification in chosen stereographic coordinates on
the standard spheres, including its value at infinity. -/
def close (p : S₁) (q : S₃) (L : Euclid 1≃L[ℝ]ℝ) (J : Euclid 3≃L[ℝ]Slice)
    (a : ℝ→Slice) (x : S₁) : S₃ :=
  if x=p then q else (puncture q J).symm (a (puncture p L x))

/-- Surjectivity on smooth knot isotopy classes of one-point
compactification of *unframed* long embeddings. -/
def ClosureSurjective : Prop := ∀ K : ClassicalKnot,
  ∃ (a : ℝ→Slice),IsSmoothEmbedding 𝓘(ℝ,ℝ) sliceModel ∞ a ∧
    (∀ t,1≤|t| → a t=straight t) ∧
    ∃ (p : S₁) (q : S₃) (L : Euclid 1≃L[ℝ]ℝ) (J : Euclid 3≃L[ℝ]Slice) (F : Isotopy),
      F.start=K ∧ F.finish.val=close p q L J a

/-- A relative tubular neighborhood theorem for the normal plane of a
proper smooth line that is standard on both tails. The chart is defined
on a neighborhood of the zero section of arbitrary shape. -/
def RelativeTubular : Prop := ∀ (a : ℝ→Slice),
  IsSmoothEmbedding 𝓘(ℝ,ℝ) sliceModel ∞ a → (∀ t,1≤|t| → a t=straight t) →
    Nonempty (RelativeGerm a)

private theorem punctured_closed {p : S₁} {q : S₃} {L : Euclid 1≃L[ℝ]ℝ}
    {J : Euclid 3≃L[ℝ]Slice} {a : ℝ→Slice} {K : ClassicalKnot}
    (h : K.val=close p q L J a) (t : ℝ) :
    puncturedKnot K p L J t=a t := by
  have pole : K.val p=q := by rw [h]; simp [close]
  have hit := (puncture p L).map_target (x:=t) (by simp)
  have ne : (puncture p L).symm t≠p := by simpa using hit
  rw [puncturedKnot,pole,h,close,ite_eq_right ne,(puncture p L).right_inv (by simp),(puncture q J).right_inv (by simp)]

/-- Peripheral incompressibility transports through an actual ambient
homeomorphism of parametrized pairs. -/
theorem incompressible_of_pair {K W : ClassicalKnot} (h : S₃ ≃ₜ S₃)
    (pair : ∀ x,h (K.val x)=W.val x) (inc : IncompressiblePeriphery K) :
    IncompressiblePeriphery W := by
  let E := complementHomeomorph h (Homeomorph.refl S₁) pair
  intro e emb cores t coords
  let b := (h.symm : C(S₃,S₃)).comp e
  have core : range (fun z:Circle=> b (z,origin))=range K.val := by
    ext y
    constructor
    · rintro ⟨z,eqn⟩
      have m : e (z,origin)∈range W.val := cores ▸ (show e (z,origin)∈range (fun z:Circle=>e (z,origin)) from ⟨z,rfl⟩)
      obtain ⟨u,eu⟩:=m
      refine ⟨u,?_⟩
      exact h.injective ((pair u).trans (eu.trans (by rw [←eqn]; exact (h.apply_symm_apply _).symm)))
    · rintro ⟨u,rfl⟩
      have m : W.val u ∈ range (fun z:Circle=>e (z,origin)) := cores.symm ▸ (show W.val u∈range W.val from ⟨u,rfl⟩)
      obtain ⟨z,ez⟩ := m
      exact ⟨z,(congrArg h.symm (ez.trans (pair u).symm)).trans (h.symm_apply_apply _)⟩
  have mono := inc b (h.symm.isEmbedding.comp emb) core ((E.symm : C(OpenComplement W.val,OpenComplement K.val)).comp t)
    (fun z w=>congrArg h.symm (coords z w))
  intro u v same
  apply mono
  simp only [onLoops_comp,same]

/-- The change of representative preserves the given orientation of S³
when it is the endpoint of the ambient isotopy. -/
theorem positive_endpoint (e : S₃ ≃ₜ S₃) (h : (ContinuousMap.id S₃).Homotopic (e : C(_,_)))
    (o : Orientation 3 S₃) : (integralHomology 3).map (TopCat.ofHom (e : C(_,_))) (o 1)=o 1 := by
  let F : TopCat.of S₃ ⟶ TopCat.of S₃ := TopCat.ofHom (e : C(_,_))
  have H : TopCat.Homotopy (𝟙 (TopCat.of S₃)) F := h.some
  have eqn := H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 3
  change (integralHomology 3).map F _=_
  rw [←show (integralHomology 3).map (𝟙 _)=(integralHomology 3).map F from eqn,
    (integralHomology 3).map_id]
  rfl

/-- Each original parameter value is retained by the ambient change.
The punctured model is obtained by two positive axial dilations and its
tube is constructed from a relative germ. -/
theorem parameterized_presentation (closure : ClosureSurjective) (extend : ExtendIsotopy)
    (tubular : RelativeTubular) (K : ClassicalKnot) :
    ∃ (W : ClassicalKnot) (e : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃) (P : FramedPresentation W),
      (ContinuousMap.id S₃).Homotopic (e.toHomeomorph : C(_,_)) ∧
      (∀ x,e (K.val x)=W.val x) ∧
      ∀ t,P.arc.arc t=puncturedKnot W P.puncturePoint P.sourceAxes P.ambientAxes t := by
  obtain ⟨a,emb,ends,p,q,L,J,F,start,finish⟩:=closure K
  obtain ⟨e,he,pair⟩:=extend F
  obtain ⟨T⟩:=tubular a emb ends
  obtain ⟨B,D,A,_,on_axis⟩:=cylinder T
  have agree (t : ℝ) : (axis B).arc t=puncturedKnot F.finish p (L.trans D) (J.trans A) t := by
    change B.chart (t,0)=_
    rw [on_axis]
    exact congrArg A (punctured_closed finish (D.symm t)).symm
  let P := presentation B p (L.trans D) (J.trans A) (congrArg range (funext agree))
  exact ⟨F.finish,e,P,he,start ▸ pair,agree⟩

/-- The original knot and each parameter value are carried by one ambient
diffeomorphism homotopic to the identity. The normal circle in precisely
those coordinates evaluates to +1, and the axial parameter is the identity. -/
theorem signed_presentation (closure : ClosureSurjective) (extend : ExtendIsotopy)
    (tubular : RelativeTubular) {o₁ : Orientation 1 S₁} {o₃ : Orientation 3 S₃}
    (J : Covered o₁ o₃) :
    ∃ (W : ClassicalKnot) (h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃) (P : FramedPresentation W)
      (pair : ∀ x,h (J.knot.val x)=W.val x),
      (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧
      (∀ t,FramedPresentation.axialParameter P t=t) ∧
      let change:=(complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
      let E:=(presentedComplement P.arc W P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq).trans change
      J.cover.inCoordinates (sliceBaseChange P.cutoff J.cover E) (meridian P.cutoff.normalCircle 1)=.ofAdd 1 := by
  obtain ⟨W,h,F,pos,pair,exactParam⟩:=parameterized_presentation closure extend tubular J.knot
  let change:=(complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
  obtain ⟨P,hP,sign⟩:=LongReflection.signed_parameter (J:=J) F exactParam change
  refine ⟨W,h,P,pair,pos,fun t=>P.punctured_injective ?_,sign⟩
  exact (FramedPresentation.axial_agrees P t).symm.trans (hP t)

theorem signed (closure : ClosureSurjective) (extend : ExtendIsotopy) (tubular : RelativeTubular)
    {o₁ : Orientation 1 S₁} {o₃ : Orientation 3 S₃}
    (K : Covered o₁ o₃) (inc : IncompressiblePeriphery K.knot) :
    ∃ m : OrientedLongModel K, IncompressiblePeriphery m.representative := by
  obtain ⟨W,h,P,pair,_,_,pos⟩:=signed_presentation closure extend tubular K
  let E := (complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
  exact ⟨⟨W,P,E,pos⟩,incompressible_of_pair h.toHomeomorph pair inc⟩

end EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.incompressible_of_pair
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.positive_endpoint
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.parameterized_presentation
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.signed
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.signed_presentation
