import VIIIDiscreteRigidity
import VIIIPrincipal
import VIIIProjectiveIsometries
import VIIITruncatedCusp

/-! Direct knot selection and geometric assembly from lattice representation rigidity. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.KnotChoice.DiscreteSupply
open Seed Seed.FillTransport Rim Rim.History Labels RecognizedTower PhysicalLaurent FramedSeedGroups
open ConditionalSphere ProductChartTurn Kleinian SeifertGeometry
open private assembleRows from VIIIPortableFamily

local notation "o₁" => round 0
local notation "o₃" => round 2
local notation "Input" => FramedInput o₁ o₃
local notation "Λ" => LaurentPolynomial ℤ
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (lt_of_lt_of_le (by decide : 0<3) hg)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation
attribute [local irreducible] Embedded.perform DiskHistory.preliminary integralOrientation
  ProductMarking.actual DiskWhiskers.base Horizontal.base AnnularCut.removed

def Selection (K : Covered o₁ o₃) : Prop :=
    ∃ (sharp vert : FramedInput o₁ o₃) (later : ℕ→FramedInput o₁ o₃),
      Nonempty (sharp.closedKnot.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule) ∧
      Subsingleton vert.closedKnot.cover.AlexanderModule ∧
      (∀i,Subsingleton (later i).closedKnot.cover.AlexanderModule) ∧
      (∀i j,i≠j → ¬Nonempty (EvenReflectKnot.localGroup (later i).model.frame.cutoff ≃* EvenReflectKnot.localGroup (later j).model.frame.cutoff)) ∧
      ∀i,¬∃ f : EvenReflectKnot.localGroup vert.model.frame.cutoff→*EvenReflectKnot.localGroup (later i).model.frame.cutoff,Injective f

theorem select (rigid : DiscreteRigidity) (gen : ClassicalSupply.PositiveGenerator o₁ o₃)
    (forms : ∀ K, ∃ V,IsSeifert K V) (pres : Presentation) (skew : SeifertType)
    (friedl : Friedl) (large : Kalfagianni)
    (straight : ∀ J : Covered o₁ o₃,Hyperbolic J.knot →
      ∃ m : OrientedLongModel J,Rim.OrientedCap.IncompressiblePeriphery m.representative)
    (facts : ∀ J : Covered o₁ o₃,Hyperbolic J.knot → HyperbolicGroupFacts J.group)
    (K : Covered o₁ o₃) : Selection K := by
  classical
  let rel (J : Covered o₁ o₃) (V : Seifert.Form) := IsSeifert J.knot V
  have F (J : Covered o₁ o₃) (V : Seifert.Form) (h : rel J V) (_ : ¬Subsingleton J.cover.AlexanderModule) :
      ∃ (A : Covered o₁ o₃) (W : Seifert.Form),Hyperbolic A.knot ∧ rel A W ∧ Seifert.SEquivalent W V := by
    obtain ⟨L,W,hL,hW,eqv⟩:=friedl V (skew J.knot V h)
    obtain ⟨A,ka⟩:=covered_of_meridian o₁ o₃ (ClassicalSupply.meridional gen) L
    exact ⟨A,W,ka ▸ hL,(by simpa [rel,ka] using hW),eqv⟩
  have Kf (h : ℝ) : ∃ (A : Covered o₁ o₃) (V : Seifert.Form),Hyperbolic A.knot ∧ h<knotVolume A.knot ∧
      rel A V ∧ IsUnit (matrix V.pairing).det := by
    obtain ⟨n,hn⟩:=exists_nat_gt h
    obtain ⟨L,hL,vol,V,mat,unit⟩:=large n
    obtain ⟨A,ka⟩:=covered_of_meridian o₁ o₃ (ClassicalSupply.meridional gen) L
    exact ⟨A,V,ka ▸ hL,ka ▸ hn.trans vol,(by simpa [rel,ka] using mat),unit⟩
  obtain ⟨sharp,L,hs,eqv,hl,mono,distinct,_⟩:=prescribed_and_trivial Hyperbolic knotVolume rel
    (fun J=>forms J.knot) pres F Kf rigid.ordinary_volume K [] (by simp)
  let input (A : Covered o₁ o₃) (h : Hyperbolic A.knot) : Input :=
    let m:=(straight A h).choose
    ⟨A,m,m.frame.infinite (straight A h).choose_spec (KnotAbelianization.preferred m.frame.tube),m.localFacts (facts A h)⟩
  let source:=input (L 0) (hl 0).1
  let target (n:ℕ):=input (L (n+1)) (hl (n+1)).1
  refine ⟨input sharp hs,source,target,eqv,(hl 0).2,fun i=>(hl (i+1)).2,?_,?_⟩
  · rintro i j ne ⟨e⟩
    exact distinct (i+1) (j+1) (by omega) ⟨(target i).model.group.symm.trans (e.trans (target j).model.group)⟩
  · rintro i ⟨f,inj⟩
    let e:=source.model.group.symm
    let d:=(target i).model.group
    exact rigid.excludes _ _ (hl 0).1 (hl (i+1)).1 (mono (Nat.zero_lt_succ i))
      ⟨d.toMonoidHom.comp (f.comp e.toMonoidHom),d.injective.comp (inj.comp e.injective)⟩

theorem portable (laws : SurfaceInputs g hg) (K : Covered o₁ o₃) (supply : Selection K) : PortableFamily hg K := by
  obtain ⟨sharp,vert,later,sharpModule,vertZero,laterZero,different,noEmbed⟩ := supply
  let C : Fin g→Input:=familyDisk sharp vert
  let arcs:=fun i=>(C i).model.frame.arc
  let ss:=fun i=>(C i).model.frame.cutoff
  obtain ⟨B,u,b,p,⟨start,steps,origin,n,sign,_,who,eqB⟩,prepared,foreign⟩:=
    SignedVariableDiskParity.realized vert.model.frame.cutoff vert.model.frame.tube g hg vert.model.frame.tube
      vert.longitudeInfinite vert.localGroups arcs ss (fun i=>(C i).model.frame.tube) (fun i=>(C i).longitudeInfinite)
      (fun i=>(C i).localGroups)
  subst B
  have h:=portable_spectra hg (start.perform (steps.map FramedSite.site)) u b p prepared foreign
    laws.transitive laws.representatives laws.twists laws.connected laws.generators laws.generate
    laws.centerless laws.classification laws.simpleIsotopy
  exact assembleRows hg K sharp vert later sharpModule vertZero laterZero different noEmbed start u n origin sign
    steps who h

end EmbeddedSurfaces.Geometry.KnotChoice.DiscreteSupply
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.DiscreteSupply.select
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.DiscreteSupply.portable
