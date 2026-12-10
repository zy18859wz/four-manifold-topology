import VIIIHyperbolicIndex

/-! Straighten the sharp, vertical and later knots selected by their
Seifert modules and volumes. Infinite-index exclusion uses the first Betti number. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
open Rim Rim.Cutoff RimIncidence KnotAbelianization Seed
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
local notation "Λ" => LaurentPolynomial ℤ

structure Inputs (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) where
  duality : MeridianAbelianization o₁ o₃
  hyperbolic : ClassicalKnot→Prop
  volume : ClassicalKnot→ℝ
  seifert : Covered o₁ o₃→Seifert.Form→Prop
  forms : ∀ J,∃ V,seifert J V
  presentation : ∀ J V,seifert J V → Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing)
  friedl : ∀ J V,seifert J V → ¬Subsingleton J.cover.AlexanderModule →
    ∃ A W,hyperbolic A.knot ∧ seifert A W ∧ Seifert.SEquivalent W V
  kalfagianni : ∀ h:ℝ,∃ J V,hyperbolic J.knot ∧ h<volume J.knot ∧ seifert J V ∧ IsUnit (matrix V.pairing).det
  rigidity : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
    Nonempty (A.group ≃* B.group) → volume A.knot=volume B.knot
  straight : ∀ A : Covered o₁ o₃,hyperbolic A.knot →
    ∃ m : OrientedLongModel A,OrientedCap.IncompressiblePeriphery m.representative
  groupFacts : ∀ A : Covered o₁ o₃,hyperbolic A.knot → HyperbolicGroupFacts A.group
  index : Laws hyperbolic volume o₁ o₃


theorem supply (k : Inputs o₁ o₃) (K : Covered o₁ o₃) :
    ∃ (sharp vert : FramedInput o₁ o₃) (later : ℕ→FramedInput o₁ o₃),
      Nonempty (sharp.closedKnot.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule) ∧
      Subsingleton vert.closedKnot.cover.AlexanderModule ∧
      (∀i,Subsingleton (later i).closedKnot.cover.AlexanderModule) ∧
      (∀i j,i≠j → ¬Nonempty (EvenReflectKnot.localGroup (later i).model.frame.cutoff ≃* EvenReflectKnot.localGroup (later j).model.frame.cutoff)) ∧
      ∀i,¬∃ f : EvenReflectKnot.localGroup vert.model.frame.cutoff→*EvenReflectKnot.localGroup (later i).model.frame.cutoff,Injective f := by
  classical
  obtain ⟨sharp,L,hs,eqv,hl,mono,distinct,_⟩:=prescribed_and_trivial k.hyperbolic k.volume k.seifert
    k.forms k.presentation k.friedl k.kalfagianni k.rigidity K [] (by simp)
  let input (A : Covered o₁ o₃) (h : k.hyperbolic A.knot) : FramedInput o₁ o₃ :=
    let m:=(k.straight A h).choose
    ⟨A,m,m.frame.infinite (k.straight A h).choose_spec (preferred m.frame.tube),m.localFacts (k.groupFacts A h)⟩
  let source:=input (L 0) (hl 0).1
  let target (n:ℕ):=input (L (n+1)) (hl (n+1)).1
  refine ⟨input sharp hs,source,target,eqv,(hl 0).2,fun i=>(hl (i+1)).2,?_,?_⟩
  · rintro i j ne ⟨e⟩
    exact distinct (i+1) (j+1) (by omega) ⟨(target i).model.group.symm.trans (e.trans (target j).model.group)⟩
  · rintro i ⟨f,inj⟩
    have excludes := k.index.excludes _ _ (hl 0).1 (hl (i+1)).1
      (k.groupFacts _ (hl 0).1).nonsolvable (mono (Nat.zero_lt_succ i))
    let e:=source.model.group.symm
    let d:=(target i).model.group
    exact excludes ⟨d.toMonoidHom.comp (f.comp e.toMonoidHom),d.injective.comp (inj.comp e.injective)⟩

end EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.supply
