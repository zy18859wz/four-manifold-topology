import VIIIKnotSupply
import ConditionalAmbientTheorem

/-! The same portable family from the Scott-core rank criterion. The two
small assembly helpers are local because their Phase VII counterparts
belong to the private implementation of PortableSphereFamily. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
open Seed Seed.FillTransport Rim Rim.History Labels RecognizedTower PhysicalLaurent FramedSeedGroups
open ConditionalSphere ProductChartTurn

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
local notation "Input" => FramedInput o₁ o₃
local notation "Λ" => LaurentPolynomial ℤ
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (lt_of_lt_of_le (by decide : 0<3) hg)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation
attribute [local irreducible] Embedded.perform DiskHistory.preliminary integralOrientation
  ProductMarking.actual DiskWhiskers.base Horizontal.base AnnularCut.removed

/-- Projection to the sole possibly nonzero factor is a linear equivalence. -/
private def onlyFactor {I : Type} [DecidableEq I] (M : I→Type) [∀ i,AddCommGroup (M i)]
    [∀ i,Module Λ (M i)] (i : I) (h : ∀ j,j≠i→Subsingleton (M j)) : (∀ j,M j) ≃ₗ[Λ] M i :=
  LinearEquiv.ofBijective (LinearMap.proj (R:=Λ) (φ:=M) i)
    ⟨fun x y eqn=>funext fun j=>by
        by_cases e : j=i
        · subst j; exact eqn
        · exact (h j e).elim _ _,
      fun x=>⟨Pi.single i x,by change Pi.single i x i=x; simp⟩⟩

private theorem assembleRows (K : Covered o₁ o₃) (sharp vert : Input) (later : ℕ→Input)
    (sharpModule : Nonempty (sharp.closedKnot.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule))
    (vertZero : Subsingleton vert.closedKnot.cover.AlexanderModule)
    (laterZero : ∀ i,Subsingleton (later i).closedKnot.cover.AlexanderModule)
    (separate : ∀ i j,i≠j→ ¬Nonempty
      (EvenReflectKnot.localGroup (later i).model.frame.cutoff ≃* EvenReflectKnot.localGroup (later j).model.frame.cutoff))
    (noEmbed : ∀ i,¬∃ f : EvenReflectKnot.localGroup vert.model.frame.cutoff →*
      EvenReflectKnot.localGroup (later i).model.frame.cutoff, Injective f)
    (start : Embedded Σ₀ S₄) (u : surface g) (n : start.NormalizedAt u)
    (origin : start.map=DiskHistory.preliminary pole chart (fun i : Fin g=>(familyDisk sharp vert i).model.frame.arc))
    (sign : ∀ access, MixedHistoryAlexander.InitialSign pos
      (fun i : Fin g=>(familyDisk sharp vert i).model.frame.arc)
      (fun i : Fin g=>(familyDisk sharp vert i).model.frame.cutoff) start origin u n access)
    (vertical : List (FramedSite Σ₀)) (who : ∀ a∈vertical,a.knot=vert.model.frame.arc)
    (spectra : PortableSpectra hg (start.perform (vertical.map FramedSite.site)) (EvenReflectKnot.localGroup vert.model.frame.cutoff)) :
    PortableFamily hg K := by
  classical
  let C : Fin g→Input:=familyDisk sharp vert
  let arcs:=fun i=>(C i).model.frame.arc
  let ss:=fun i=>(C i).model.frame.cutoff
  let steps:=vertical.map FramedSite.site
  let B:=start.perform steps
  let nB:=start.normalized_history u steps n
  obtain ⟨N,q,A,_,marks,groups,distinct⟩:=portable_rows_of_spectra B (closedSurface_hasGenus g pos) spectra
    (fun i=>(later i).model.frame.arc) (fun i=>(later i).model.frame.cutoff) (fun i=>(later i).model.frame.tube)
    (fun i=>(later i).longitudeInfinite) (fun i=>(later i).localGroups) separate noEmbed
  let Y (r : ℕ):=B.perform (List.ofFn (A r))
  let norms (r : ℕ) : (Y r).NormalizedAt u := B.normalized_history u (List.ofFn (A r)) nB
  let : PathConnectedSpace (OpenComplement (DiskHistory.preliminary pole chart arcs)) := by
    rw [←origin]
    exact Rim.surfaceComplement_pathConnected start.surfaceIn
  let path:=PathConnectedSpace.somePath (DiskAssembly.terminalMeridian pole chart arcs ori fourSphereOrientation ss pos).1
    (MixedHistoryAlexander.diskPoint pos arcs start origin u)
  let disk:=MixedHistoryAlexander.disk_product pos arcs ss (FramedInput.diskData C) start origin u n path (sign path)
  let first : Fin g:=⟨0,pos⟩
  let M (i : Fin g):=(C i).closedKnot.cover.AlexanderModule
  have m (j : Fin g) (e : j≠first) : Subsingleton (M j) := by
    change Subsingleton ((familyDisk sharp vert j).closedKnot.cover.AlexanderModule)
    rw [familyDisk,ite_eq_right (show j.val≠0 from fun h=>e (Fin.ext h))]
    exact vertZero
  have atZero : M first ≃ₗ[Λ] sharp.closedKnot.cover.AlexanderModule := by
    change (familyDisk sharp vert first).closedKnot.cover.AlexanderModule ≃ₗ[Λ] _
    rw [familyDisk,ite_eq_left (show first.val=0 from rfl)]
  let old := trivial_history start u n steps (by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact vert.trivial_site vertZero b.site (who b hb))
  have formula (r : ℕ) : Nonempty (Alexander.Carrier (mark (Y r) u (norms r)) ≃ₗ[Λ] K.cover.AlexanderModule) := by
    let rest:=trivial_history B u nB (List.ofFn (A r)) (by
      intro a ha; obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
      exact (later (Nat.pair r i.val)).trivial_site (laterZero _) (A r i) (marks r i).1)
    exact ⟨rest.trans (old.trans (disk.trans ((onlyFactor M first m).trans (atZero.trans sharpModule.some))))⟩
  exact ⟨u,q,Y,norms,fun r=>⟨(groups r).1,(groups r).2.1,(groups r).2.2.1,(groups r).2.2.2,formula r⟩,distinct⟩

/-- The rank obstruction is used once, to select the knots. Geometric
realization, normalized push-off and Alexander calculations then apply to
the same family. -/
theorem portable (laws : SurfaceInputs g hg) (k : Inputs o₁ o₃)
    (K : Covered o₁ o₃) : PortableFamily hg K := by
  obtain ⟨sharp,vert,later,sharpModule,vertZero,laterZero,different,noEmbed⟩ := supply k K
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

#print axioms assembleRows
end EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.portable
