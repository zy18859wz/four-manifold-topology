import MixedHistoryAlexander
import InfiniteRigidSphere
import TrivialLeafModule
import EndpointChartCover

/-! A prescribed covered knot and one infinite family of based physical
histories. Two geometric sign tests suffice for the Laurent conclusion
on the same embeddings that have the rigidity and inequivalence proofs. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open KnotChoice Rim Rim.Cutoff Rim.History Labels FramedSeedGroups
open PhysicalLaurent
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
local notation "Input" => FramedInput o₁ o₃
local notation "Λ" => LaurentPolynomial ℤ

/-- Disk zero carries the prescribed module. Every other preliminary disk
uses the same knot as the vertical replacements. -/
def familyDisk {g : ℕ} (sharp vert : Input) (i : Fin g) : Input :=
  if i.val=0 then sharp else vert

private def singleFactor {g : ℕ} (h : 0<g) (sharp vert : Input)
    (zero : Subsingleton vert.closedKnot.cover.AlexanderModule) :
    ((i : Fin g) → (familyDisk sharp vert i).closedKnot.cover.AlexanderModule) ≃ₗ[Λ]
      sharp.closedKnot.cover.AlexanderModule := by
  let i : Fin g := ⟨0,h⟩
  let M (j : Fin g) := (familyDisk sharp vert j).closedKnot.cover.AlexanderModule
  let f := LinearMap.proj (R:=Λ) (φ:=M) i
  have one : familyDisk sharp vert i=sharp := ite_eq_left rfl
  have equiv : ((j : Fin g) → M j) ≃ₗ[Λ] M i := by
    refine LinearEquiv.ofBijective f ⟨?_,?_⟩
    · intro x y eqn
      funext j
      by_cases hj : j=i
      · subst j; exact eqn
      · have non : j.val≠0 := fun e=>hj (Fin.ext e)
        have trivial : Subsingleton (M j) := by
          change Subsingleton (familyDisk sharp vert j).closedKnot.cover.AlexanderModule
          rw [familyDisk,ite_eq_right non]; exact zero
        exact trivial.elim _ _
    · intro w
      refine ⟨Pi.single i w,?_⟩
      change (Pi.single i w : (j : Fin g) → M j) i=w
      simp
  change ((j : Fin g) → M j) ≃ₗ[Λ] _
  refine equiv.trans (show M i ≃ₗ[Λ] sharp.closedKnot.cover.AlexanderModule from ?_)
  change (familyDisk sharp vert i).closedKnot.cover.AlexanderModule ≃ₗ[Λ] _
  rw [one]

variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (lt_of_lt_of_le (by decide : 0<3) hg)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation
attribute [local irreducible] Embedded.perform DiskHistory.preliminary integralOrientation
  ProductMarking.actual DiskWhiskers.base Horizontal.base AnnularCut.removed

/-- The basepoint, vertical steps, rows and their exterior normalization
precede the sign tests. The latter construct covers on the displayed family. -/
def FamilyAtCharts (K : Covered o₁ o₃) (sharp vert : Input) (later : ℕ→Input) : Prop :=
  let C : Fin g → Input := familyDisk sharp vert
  let arcs := fun i=>(C i).model.frame.arc
  let ss := fun i=>(C i).model.frame.cutoff
  ∃ (start : Embedded Σ₀ S₄) (origin : start.map=DiskHistory.preliminary pole chart arcs)
    (u : surface g) (n : start.NormalizedAt u) (vertical : List (FramedSite Σ₀))
    (N : ℕ) (q : ℕ→surface g) (A : ℕ→Fin N→Site Σ₀),
    let B:=start.perform (vertical.map FramedSite.site)
    let Y:=fun r=>B.perform (List.ofFn (A r))
    vertical.length=1+g%2 ∧ (∀ a∈vertical,a.knot=vert.model.frame.arc) ∧ 2*g≤N ∧
    (∀ r i,(A r i).knot=(later (Nat.pair r i.val)).model.frame.arc) ∧
    (∀ r,HasGenus (Y r).surfaceIn.surface g ∧ (Y r).NormalizedAt (q r) ∧ Injective ((Y r).push (q r)) ∧
      topExtendable (Y r).surfaceIn=⊥ ∧ smoothExtendable (Y r).surfaceIn=⊥) ∧
    (∀ r m,r≠m → ¬TopologicallyEquivalent (Y r).surfaceIn (Y m).surfaceIn) ∧
    ((∃ p,MixedHistoryAlexander.InitialSign pos arcs ss start origin u n p) →
      (∀r,ChartTurn (Y r) u) →
      ∃ P : ∀r,SignedCover (Y r), ∀r,Nonempty ((P r).AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule))

private def diskComparison (K : Covered o₁ o₃) (sharp vert : Input)
    (eqv : Nonempty (sharp.closedKnot.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule))
    (zero : Subsingleton vert.closedKnot.cover.AlexanderModule)
    (C : Fin g→Input := familyDisk sharp vert) (hc : C=familyDisk sharp vert := by rfl)
    (start : Embedded Σ₀ S₄)
    (origin : start.map=DiskHistory.preliminary pole chart (fun i=>(C i).model.frame.arc))
    (u : surface g) (n : start.NormalizedAt u)
    (p) (sign : MixedHistoryAlexander.InitialSign pos (fun i=>(C i).model.frame.arc)
      (fun i=>(C i).model.frame.cutoff) start origin u n p) :
    Alexander.Carrier (mark start u n) ≃ₗ[Λ] K.cover.AlexanderModule := by
  subst C
  let C : Fin g→Input := familyDisk sharp vert
  let d := MixedHistoryAlexander.disk_product pos (fun i=>(C i).model.frame.arc)
    (fun i=>(C i).model.frame.cutoff) (FramedInput.diskData C) start origin u n p sign
  exact d.trans ((singleFactor pos sharp vert zero).trans eqv.some)

private theorem rowCovers {S : ClosedOriented 2} {X : ClosedOriented 4}
    (K : Covered o₁ o₃) (start : Embedded S X) (u : S.carrier) (n : start.NormalizedAt u)
    (vertical : List (FramedSite S)) {N : ℕ} (A : ℕ→Fin N→Site S)
    (vzero : ∀a∈vertical,Subsingleton (Alexander.Carrier (siteMark a.site)))
    (rzero : ∀r i,Subsingleton (Alexander.Carrier (siteMark (A r i))))
    (disk : Alexander.Carrier (mark start u n) ≃ₗ[Λ] K.cover.AlexanderModule) :
    let B := start.perform (vertical.map FramedSite.site)
    let Y := fun r=>B.perform (List.ofFn (A r))
    (∀ r, ChartTurn (Y r) u) →
      ∃ P : ∀r,SignedCover (Y r), ∀r, Nonempty ((P r).AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule) := by
  let steps := vertical.map FramedSite.site
  let B := start.perform steps
  let nB := start.normalized_history u steps n
  let first := trivial_history start u n steps (by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact vzero j hj)
  dsimp only
  intro turns
  have row (r : ℕ) : ∃ P : SignedCover (B.perform (List.ofFn (A r))),
      Nonempty (P.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule) := by
    let rest := trivial_history B u nB (List.ofFn (A r)) (by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact rzero r i)
    obtain ⟨P,⟨e⟩⟩ := cover_at_turn (B.perform (List.ofFn (A r))) u
      (B.normalized_history u (List.ofFn (A r)) nB) (turns r)
    exact ⟨P,⟨e.trans (rest.trans (first.trans disk))⟩⟩
  exact ⟨fun r=>(row r).choose,fun r=>(row r).choose_spec⟩

/-- For a framed supply of knots and the conventional surface inputs, both
rigidity conclusions and pairwise inequivalence precede the two chart tests.
If these pass, one actual positive cover per row realizes the prescribed module. -/
theorem classical_family_at_charts (K : Covered o₁ o₃) (sharp vert : Input) (later : ℕ→Input)
    (sharpModule : Nonempty (sharp.closedKnot.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule))
    (vertZero : Subsingleton vert.closedKnot.cover.AlexanderModule)
    (laterZero : ∀i,Subsingleton (later i).closedKnot.cover.AlexanderModule)
    (separate : ∀ i j,i≠j→ ¬Nonempty
      (EvenReflectKnot.localGroup (later i).model.frame.cutoff ≃* EvenReflectKnot.localGroup (later j).model.frame.cutoff))
    (noEmbed : ∀ i,¬∃ f : EvenReflectKnot.localGroup vert.model.frame.cutoff →*
      EvenReflectKnot.localGroup (later i).model.frame.cutoff, Injective f)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀) :
    FamilyAtCharts hg K sharp vert later := by
  let C : Fin g→Input := familyDisk sharp vert
  let arcs := fun i=>(C i).model.frame.arc
  let ss := fun i=>(C i).model.frame.cutoff
  obtain ⟨B,u,b,p,⟨start,vertical,origin,n,len,who,rfl⟩,ready,foreign⟩ :=
    MixedVolumeSeed.realized vert.model.frame.cutoff g hg vert.model.frame.tube vert.longitudeInfinite
      vert.localGroups arcs ss (fun i=>(C i).model.frame.tube) (fun i=>(C i).longitudeInfinite)
      (fun i=>(C i).localGroups)
  let B:=start.perform (vertical.map FramedSite.site)
  have spectra:=spectral_histories hg B u b p ready foreign trans smooth tw connected G gen centerless classify simple
  obtain ⟨N,q,A,count,marks,groups,distinguish⟩:=rigid_rows_of_spectra B (closedSurface_hasGenus g pos) spectra
    (fun i=>(later i).model.frame.arc) (fun i=>(later i).model.frame.cutoff) (fun i=>(later i).model.frame.tube)
    (fun i=>(later i).longitudeInfinite) (fun i=>(later i).localGroups) separate noEmbed
  refine ⟨start,origin,u,n,vertical,N,q,A,len,who,count,fun r i=>(marks r i).1,groups,distinguish,?_⟩
  rintro ⟨access,sign⟩
  apply rowCovers K start u n vertical A (fun a ha=>vert.trivial_site vertZero a.site (who a ha))
    (fun r i=>(later (Nat.pair r i.val)).trivial_site (laterZero _) (A r i) (marks r i).1)
    (diskComparison hg K sharp vert sharpModule vertZero C rfl start origin u n access sign)

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.classical_family_at_charts
