import ArcMarkedPolygon
import ArcMarkedTraversal
import ArcMarkedBanks

/-! Transfer from an ordinary marked cut-to-polygon homotopy equivalence.
Only the two oriented perimeter laps and one access arc are marked; the
comparison has no group, basis, stable-letter or exterior conditions. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open HNNLongitude SurgerySpan RimIncidence RoofStep Seed ProductMarking PageBoundary
open Seed.HorizontalBank Seed.PolygonTransport
variable {S : ClosedOriented 2} (A : Site S)
variable (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
  (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1))
local notation "P" => A.nativeCover conn
local notation "C" => A.nativeCut conn essential
local notation "wide" => AnnularCut.thick_connected A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le conn
local notation "ring" => ArcMarkedBanks.circle A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide
local notation "turnAt" => ArcMarkedBanks.bankTurn A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide

def lap (b : Bool) : Path ((P).leftInclusion () b ((P).overlapBasepoint () b))
    ((P).leftInclusion () b ((P).overlapBasepoint () b)) := by
  cases b with
  | false => exact (Cutoff.turn.map ((ring) false).continuous).map ((P).leftInclusion () false).continuous
  | true => exact (Cutoff.turn.map ((ring) true).continuous).map ((P).leftInclusion () true).continuous

private theorem left_lap (b : Bool) : toPathClass ((P).left () b ((turnAt) b)) =
    (P).leftPath () b ▷ .mk (lap A conn b) ▷ ((P).leftPath () b).symm := by
  change toPathClass (mapBasedLoops ((P).leftInclusion () b) ((P).leftPath () b) ((turnAt) b))=_
  rw [toPathClass_mapBasedLoops]
  have standard : (winding (1:Circle)).symm (.ofAdd 1)=toLoop (.mk Cutoff.turn) :=
    ((winding _).symm_apply_eq).mpr Cutoff.winding_turn.symm
  cases b with
  | false =>
    change _ ▷ ((toPathClass (onLoops ((ring) false) 1 ((winding (1:Circle)).symm (.ofAdd 1)))).map ((P).leftInclusion () false)) ▷ _=_
    rw [standard]; rfl
  | true =>
    change _ ▷ ((toPathClass (onLoops ((ring) true) 1 ((winding (1:Circle)).symm (.ofAdd 1)))).map ((P).leftInclusion () true)) ▷ _=_
    rw [standard]; rfl

variable (a : Span A conn)
def bankElement (b : Bool) : (P).CenterGroup := (P).left () b ((turnAt) b)

theorem raw_boundaries :
    toPathClass (bankElement A conn false)=.mk (lap A conn false) ∧
    toPathClass (bankChange A conn a * bankElement A conn true * (bankChange A conn a)⁻¹)=
      (.mk a : Arrow _ _) ▷ .mk (lap A conn true) ▷ (.mk a : Arrow _ _).symm := by
  letI : PathConnectedSpace ↥((AnnularCut.removed A.cylinder A.cutoff.d)ᶜ):=(P).connU
  have neg : (P).leftPath () false=.refl (P).center:=Transport.normalizedPathClass_self _
  constructor
  · unfold bankElement
    rw [left_lap A conn false,neg]; simp
    exact Path.Homotopic.Quotient.trans_refl (.mk (lap A conn false))
  · unfold bankElement
    rw [toPathClass_mul,toPathClass_mul,left_lap A conn true]
    change ((.mk a ▷ ((P).leftPath () true).symm) ▷ ((P).leftPath () true ▷ _ ▷ ((P).leftPath () true).symm)) ▷
      (.mk a ▷ ((P).leftPath () true).symm).symm=_
    simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]

theorem adjusted_boundaries :
    toPathClass (BankChange.cut C (bankChange A conn a)).plus=.mk (lap A conn false) ∧
    toPathClass (BankChange.cut C (bankChange A conn a)).minus=
      (.mk a : Arrow _ _) ▷ .mk (lap A conn true) ▷ (.mk a : Arrow _ _).symm := by
  obtain ⟨h₀,h₁⟩:=ArcMarkedBanks.cut_boundaries A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide essential
  have h:=raw_boundaries A conn a
  change toPathClass (C).plus=_ ∧ toPathClass (bankChange A conn a * (C).minus * (bankChange A conn a)⁻¹)=_
  rw [h₀,h₁]
  exact h

private def moveLap {X : Type} [TopologicalSpace X] {x y : X} (h : x=y) (p : Path x x) : Path y y :=
  p.cast h.symm h.symm
private theorem moveLap_class {X : Type} [TopologicalSpace X] {x y : X} (h : x=y) (p : Path x x) :
    toPathClass (castGroup h (toLoop (.mk p)))=.mk (moveLap h p) := by subst y; rfl

def mainLap (r : ℕ) : Path (south (2*r+1)) (south (2*r+1)) :=
  moveLap (rootSouth _) ((MainBoundaryTurn.onceAround (2*r+1) (by omega)).map (valMap _).continuous)

private theorem mainLap_class (r : ℕ) :
    toPathClass (SeamLongitudes.main (2*r+1) (by omega))=.mk (mainLap r) := moveLap_class .. 

/-- An ordinary homotopy equivalence to the concrete compact page with a
homotopy-commuting marked diagram. The three equations are endpoint-fixed
path homotopies for an oriented lap at each bank and the single spanning arc.
The two endpoint traces allow the marked points to move. -/
structure Comparison (r : ℕ) where
  map : ContinuousMap.HomotopyEquiv (P).U (Page (2*r+1))
  neg : Arrow (OddAccess.q₂ r).val (map (P).center)
  pos : Arrow (south (2*r+1)) (map (tip A conn))
  span : (.mk (OddAccess.beta r) ▷ neg) ▷ (.mk a : Arrow _ _).map map.toFun=pos
  negative : neg ▷ (.mk (lap A conn false) : Arrow _ _).map map.toFun ▷ neg.symm=.mk (OddBoundaryWord.lap r)
  positive : pos ▷ (.mk (lap A conn true) : Arrow _ _).map map.toFun ▷ pos.symm=.mk (mainLap r)

variable {A conn a} {r : ℕ} (M : Comparison A conn a r)
private def access : Arrow (south (2*r+1)) (M.map (P).center) := .mk (OddAccess.beta r) ▷ M.neg
def Comparison.pageEquiv : (P).CenterGroup ≃* Loops (Page (2*r+1)) (south _) :=
  (loopEquiv M.map (P).center).trans (rebase (_root_.Quotient.out (access M)))
private theorem pageEquiv_class (p : (P).CenterGroup) :
    toPathClass (M.pageEquiv p)=access M ▷ (toPathClass p).map M.map.toFun ▷ (access M).symm := by
  change .mk (_root_.Quotient.out (access M)) ▷ _ ▷ (.mk (_root_.Quotient.out (access M)) : Arrow _ _).symm=_
  rw [show (.mk (_root_.Quotient.out (access M)) : Arrow _ _)=access M from _root_.Quotient.out_eq _]
  rfl

theorem Comparison.raw_marked :
    M.pageEquiv (bankElement A conn false)=SeamLongitudes.exceptional r ∧
    M.pageEquiv (bankChange A conn a * bankElement A conn true * (bankChange A conn a)⁻¹)=
      SeamLongitudes.main (2*r+1) (by omega) := by
  obtain ⟨neg,pos⟩:=raw_boundaries A conn a
  constructor
  · apply toPathClass_injective
    rw [pageEquiv_class,neg,VerticalSourceCore.exceptional_access]
    change (.mk (OddAccess.beta r) ▷ M.neg) ▷ _ ▷ (.mk (OddAccess.beta r) ▷ M.neg).symm=
      .mk (OddAccess.beta r) ▷ .mk (OddBoundaryWord.lap r) ▷ (.mk (OddAccess.beta r) : Arrow _ _).symm
    rw [←M.negative]
    simp only [rev_trans,Path.Homotopic.Quotient.trans_assoc]
  · apply toPathClass_injective
    rw [pageEquiv_class,pos,mainLap_class,←M.positive,←M.span]
    simp only [access,map_trans,map_rev,rev_trans,Path.Homotopic.Quotient.trans_assoc]

theorem Comparison.marked (ess : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    let C₀:=BankChange.cut (A.nativeCut conn ess) (bankChange A conn a)
    M.pageEquiv C₀.plus=SeamLongitudes.exceptional r ∧
    M.pageEquiv C₀.minus=SeamLongitudes.main (2*r+1) (by omega) := by
  obtain ⟨h₀,h₁⟩:=ArcMarkedBanks.cut_boundaries A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le
    (AnnularCut.thick_connected A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le conn) ess
  change M.pageEquiv (A.nativeCut conn ess).plus=_ ∧
    M.pageEquiv (bankChange A conn a * (A.nativeCut conn ess).minus * (bankChange A conn a)⁻¹)=_
  rw [h₀,h₁]
  exact M.raw_marked

/-- The signed isomorphism and the chosen bank correction are constructed
from the same spanning arc. No peripheral group equation is supplied. -/
def Comparison.intrinsic (hr : r≠0) (ess : Injective (onLoops (AnnularCut.core A.cylinder) 1)) : IntrinsicCut A where
  connected:=conn
  essential:=ess
  bankChange:=bankChange A conn a
  rank:=r
  positiveRank:=hr
  basis:=M.pageEquiv.trans (ArcMarkedPolygon.basis r)
  plus:=(congrArg (ArcMarkedPolygon.basis r) (M.marked ess).1).trans (ArcMarkedPolygon.boundary_values r).1
  minus:=(congrArg (ArcMarkedPolygon.basis r) (M.marked ess).2).trans (ArcMarkedPolygon.boundary_values r).2

theorem Comparison.stable (hr : r≠0) (ess : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    (M.intrinsic hr ess).cut.crossing=(circuit A conn a)⁻¹ :=
  (IntrinsicCut.crossing _).trans (signed_crossing A conn ess a)

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.adjusted_boundaries
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.marked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.intrinsic
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.stable
