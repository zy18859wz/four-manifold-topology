import EmbeddedSurfaces.Geometry.RimPushOffCollapse
import EmbeddedSurfaces.Geometry.RimSuccessorCharacter
import EmbeddedSurfaces.Geometry.RimSourceSlope

/-! Finite iteration of actual smooth rim replacements on a fixed parameter
surface. The intrinsic annuli and framed local knots are the input.
The exterior, outgoing tube, collapse, and section at every stage are constructed. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence Cutoff NormalUpdate RoofStep Amalgam
open Group.Abelianization
/-- A smooth framed embedding with a fixed parameter surface. -/
structure Embedded (S : ClosedOriented 2) (X : ClosedOriented 4) where
  map : S.carrier → X.carrier
  smoothEmbedding : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ map
  tube : ProductTube map
  forward : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ tube.chart
  backward : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ tube.chart.symm tube.chart.target

/-- An intrinsic annulus and a zero-framed long knot. The knot character
is supplied at its own geometric slice basepoint. -/
structure Site (S : ClosedOriented 2) where
  annulus : PartialDiffeomorph (𝓡 2) annulusModel S.carrier Annulus ∞
  full : annulus.target=univ
  knot : LongArc
  cutoff : Cutoff knot
  framed : FramedTube cutoff
  marking : Group.Abelianization (Loops _ (cutoff.normalCircle 1)) ≃* Zc
  positive : marking (of (meridian cutoff.normalCircle 1))=.ofAdd 1
  zeroLongitude : marking (of (Seed.BasedDiskGroup.toCenter cutoff (framed.constantLongitude 1)))=1

variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (A : Site S)

def Embedded.surfaceIn : SurfaceIn X := ⟨S,B.map,B.smoothEmbedding⟩
def Embedded.section := B.tube.unitSection (ContinuousMap.const _ 1)
abbrev Exterior (q : S.carrier) := Loops (OpenComplement B.map) (B.section q)
def Embedded.push (q : S.carrier) := onLoops B.section q
def Embedded.block : Coordinates B.surfaceIn :=
  TubeBlock.coordinates A.annulus A.full B.tube B.forward B.backward A.cutoff
theorem Embedded.aligned : Aligned (B.block A) A.cutoff B.tube :=
  TubeBlock.aligned (F:=B.surfaceIn) A.annulus A.full B.tube B.forward B.backward A.cutoff

local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "D" => B.tube
local notation "T" => A.framed
local notation "h" => B.aligned A
def Embedded.next : Embedded S X where
  map := (c).replaceMap A.knot
  smoothEmbedding := (c).replace_isSmoothEmbedding A.knot
  tube := nextTube c s D T h
  forward := (nextTube_smooth c s D T h B.forward B.backward).1
  backward := (nextTube_smooth c s D T h B.forward B.backward).2

private abbrev bank := entry (B.block A) A.cutoff 1
private def approach (q : S.carrier) : Path q (bank B A) := by
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  letI : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  exact PathConnectedSpace.somePath _ _
private abbrev bankCollapse := sectionCollapse (B.block A) A.cutoff B.tube A.framed (B.aligned A)
  (Path.refl (bank B A)) (entry_access _ _) A.marking A.positive

/-- Based collapse at an arbitrary surface point. Access to the marked
bank is transported along the same surface path in the two sections. -/
def Embedded.collapse (q : S.carrier) : Exterior (B.next A) q →* Exterior B q :=
  let p := approach B A q
  (rebase (p.map B.section.continuous)).toMonoidHom.comp ((bankCollapse B A).comp
    (rebase (p.map (B.next A).section.continuous)).symm.toMonoidHom)

theorem Embedded.collapse_push (q : S.carrier) (x : Loops S.carrier q) :
    B.collapse A q ((B.next A).push q x)=B.push q x := by
  let p := approach B A q
  obtain ⟨w,rfl⟩ := (rebase p).surjective x
  change rebase (p.map B.section.continuous) (bankCollapse B A
    ((rebase (p.map (B.next A).section.continuous)).symm (onLoops (B.next A).section q (rebase p w)))) =
    onLoops B.section q (rebase p w)
  rw [rebase_naturality,rebase_naturality,MulEquiv.symm_apply_apply]
  apply congrArg
  exact sectionCollapse_push c s D T h _ _ (fun _ => entry_access _ _) A.marking A.positive A.zeroLongitude w

/-- Perform the replacements in input order, retaining the smooth tube. -/
def Embedded.perform (B : Embedded S X) : List (Site S) → Embedded S X
  | [] => B
  | a::as => (B.next a).perform as

/-- Collapse the terminal exterior back to the chosen starting exterior. -/
def Embedded.collapseHistory (B : Embedded S X) (q : S.carrier) : (as : List (Site S)) → Exterior (B.perform as) q →* Exterior B q
  | [] => MonoidHom.id _
  | a::as => (B.collapse a q).comp ((B.next a).collapseHistory q as)

theorem Embedded.collapseHistory_push (q : S.carrier) (as : List (Site S)) (x : Loops S.carrier q) :
    B.collapseHistory q as ((B.perform as).push q x)=B.push q x := by
  induction as generalizing B with
  | nil => rfl
  | cons a as ih =>
    change B.collapse a q ((B.next a).collapseHistory q as (((B.next a).perform as).push q x))=_
    rw [ih,Embedded.collapse_push]

theorem Embedded.faithful_history (q : S.carrier) (as : List (Site S)) (faithful : Injective (B.push q)) :
    Injective ((B.perform as).push q) := by
  intro x y eqn
  exact faithful ((B.collapseHistory_push q as x).symm.trans
    ((congrArg (B.collapseHistory q as) eqn).trans (B.collapseHistory_push q as y)))


/-- The actual coordinate meridian generates the integral abelianization
and the normal section vanishes in it. -/
def Embedded.NormalizedAt (q : S.carrier) : Prop :=
  ∃ e : Group.Abelianization (Exterior B q) ≃* Zc,
    e (of (Boundary.meridian B.tube.boundary q))=.ofAdd 1 ∧
    ∀ x, of (B.push q x)=1

theorem Embedded.normalized_rebase {q q' : S.carrier} (p : Path q q') (norm : B.NormalizedAt q) :
    B.NormalizedAt q' := by
  obtain ⟨e,pos,null⟩ := norm
  let m := rebase (p.map B.section.continuous)
  refine ⟨m.abelianizationCongr.trans e,?_,fun x => ?_⟩
  · change e (of (m (Boundary.meridian B.tube.boundary q')))=_
    rw [show m (Boundary.meridian B.tube.boundary q') = Boundary.meridian B.tube.boundary q from
      VerticalMeridian.fiber_transport B.tube.boundary p,pos]
  · apply m.abelianizationCongr.injective
    change of (m (onLoops B.section q' x))=_
    rw [←rebase_naturality]
    exact (null (rebase p x)).trans (map_one _).symm

private theorem bank_normalized (norm : B.NormalizedAt (bank B A)) : (B.next A).NormalizedAt (bank B A) := by
  obtain ⟨e,epos,null⟩ := norm
  let q := bank B A
  let a := Path.refl q
  let hq := entry_access c s
  let m := oldMark c s D h 1 a
  let n := normalMark c s D T h 1 a hq
  let χ := (e.toMonoidHom.comp of).comp m.toMonoidHom
  have oldPos : χ (oldMeridian c s)=.ofAdd 1 := by
    change e (of (oldMark c s D h 1 a (oldMeridian c s)))=_
    rw [VerticalMeridian.oldMark_meridian]; exact epos
  have slope : χ (oldSlope c s)=1 := by
    change e (of (m (oldSlope c s)))=1
    have geom := pushes_slope c s D h 1 a
    change m (oldSlope c s)=B.push q _ at geom
    rw [geom,null,map_one]
  let μ := meridian (s).normalCircle 1
  let r := RimSurgery.collapse (oldEdge c s) μ A.marking A.positive
  let ψ := χ.comp r
  obtain ⟨_,_,_,cyc⟩ := SuccessorCharacter.extend_character c s χ
    (A.marking.toMonoidHom.comp of) oldPos slope A.positive
  have cycOld := (m.abelianizationCongr.trans e).isCyclic.mpr inferInstance
  have cycNew := n.abelianizationCongr.isCyclic.mpr (cyc cycOld (A.marking.isCyclic.mpr inferInstance))
  let η := ψ.comp n.toMonoidHom
  have pos : η (Boundary.meridian (B.next A).tube.boundary q)=.ofAdd 1 := by
    change ψ (n (Boundary.meridian (nextTube c s D T h).boundary q))=_
    rw [show ψ (n (Boundary.meridian (nextTube c s D T h).boundary q)) = _ from
      VerticalMeridian.successor_fiber c s D T h 1 a hq ψ]
    change χ (r (right _ _ (μ,1)))=_
    rw [RimSurgery.collapse_knot,A.positive]
    change χ ((oldMeridian c s) ^ (1:ℤ))=_
    rw [zpow_one,oldPos]
  let E := SuccessorCharacter.signed η _ pos cycNew
  refine ⟨E,pos,fun w => E.injective ?_⟩
  rw [map_one]
  change e (of (bankCollapse B A ((B.next A).push q w)))=1
  have eqn := sectionCollapse_push c s D T h a hq (fun _ => hq) A.marking A.positive A.zeroLongitude w
  change bankCollapse B A ((B.next A).push q w)=B.push q w at eqn
  rw [eqn,null,map_one]

theorem Embedded.normalized_next (q : S.carrier) (norm : B.NormalizedAt q) :
    (B.next A).NormalizedAt q :=
  (B.next A).normalized_rebase (approach B A q).symm
    (bank_normalized B A (B.normalized_rebase (approach B A q) norm))

theorem Embedded.normalized_history (q : S.carrier) (as : List (Site S)) (norm : B.NormalizedAt q) :
    (B.perform as).NormalizedAt q := by
  induction as generalizing B with
  | nil => exact norm
  | cons a as ih => exact ih (B.next a) (B.normalized_next a q norm)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.next
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.collapse_push
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.collapseHistory_push
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.faithful_history
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.normalized_history
