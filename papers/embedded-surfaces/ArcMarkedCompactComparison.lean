import ArcMarkedEligible

/-! The homotopy-invariant compact marked change of coordinates. Endpoints
may trace paths and all three marked-path comparisons are relative homotopies. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Seed ProductMarking PageBoundary RimIncidence
variable {S : ClosedOriented 2} (A : Site S) (a : Path (bank A false) (bank A true))

structure CompactComparison (r : ℕ) where
  map : ↥(compactCut A) ≃ₕ Page (2*r+1)
  neg : Arrow (OddAccess.q₂ r).val (map (bank A false))
  pos : Arrow (south (2*r+1)) (map (bank A true))
  span : (.mk (OddAccess.beta r) ▷ neg) ▷ (.mk a : Arrow _ _).map map.toFun=pos
  negative : neg ▷ (.mk (compactLap A false) : Arrow _ _).map map.toFun ▷ neg.symm=.mk (OddBoundaryWord.lap r)
  positive : pos ▷ (.mk (compactLap A true) : Arrow _ _).map map.toFun ▷ pos.symm=.mk (mainLap r)

variable {A a} {r : ℕ} (M : CompactComparison A a r)
local notation "inc" => AnnularCut.Compact.inclusion A.cylinder A.cutoff.d
local notation "ret" => AnnularCut.Compact.retract A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le
private def extMap := (AnnularCut.Compact.equivalence A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le).trans M.map

private def endpoint (x : compactCut A) : Arrow (M.map x) (extMap M ((inc) x)) :=
  eqArrow ((congrArg M.map (AnnularCut.Compact.retract_fixed A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le x)).symm)

private theorem cancel {Y : Type} [TopologicalSpace Y] {x y z w : Y}
    (l : Arrow x y) (k : Arrow y w) (r' : Arrow z w) (s : Arrow x z)
    (h : l ▷ k ▷ r'.symm=s) : l ▷ k=s ▷ r' := by
  rw [←h];simp [Path.Homotopic.Quotient.trans_assoc]

def CompactComparison.comparison : Comparison A (connected_of_compact M.map) (openSpan A (connected_of_compact M.map) a) r := by
  let conn:=connected_of_compact M.map
  let F:=extMap M
  let d:=endpoint M (bank A false)
  let e:=endpoint M (bank A true)
  let A₀ : Arrow _ _ := (.mk (openSpan A conn a) : Arrow _ _).map F.toFun
  let a₀ : Arrow _ _ := (.mk a : Arrow _ _).map M.map.toFun
  have along : d ▷ A₀ ▷ e.symm=a₀ :=
    pathValues ((openSpan A conn a).map F.continuous) (a.map M.map.continuous) _ _
      (fun t=>congrArg M.map (retract_span A conn a t))
  have atNeg :
      endpoint M (bank A false) ▷ (.mk (lap A conn false) : Arrow _ _).map F.toFun ▷ (endpoint M (bank A false)).symm=
        (.mk (compactLap A false) : Arrow _ _).map M.map.toFun :=
    pathValues ((lap A conn false).map F.continuous) ((compactLap A false).map M.map.continuous) _ _
      (fun t=>congrArg M.map (retract_lap A conn false t))
  have atPos :
      endpoint M (bank A true) ▷ (.mk (lap A conn true) : Arrow _ _).map F.toFun ▷ (endpoint M (bank A true)).symm=
        (.mk (compactLap A true) : Arrow _ _).map M.map.toFun :=
    pathValues ((lap A conn true).map F.continuous) ((compactLap A true).map M.map.continuous) _ _
      (fun t=>congrArg M.map (retract_lap A conn true t))
  refine ⟨F,M.neg ▷ d,M.pos ▷ e,?_,?_,?_⟩
  · change (.mk (OddAccess.beta r) ▷ (M.neg ▷ d)) ▷ A₀=M.pos ▷ e
    calc
      _ = (.mk (OddAccess.beta r) ▷ M.neg) ▷ (d ▷ A₀) := by simp [Path.Homotopic.Quotient.trans_assoc]
      _ = (.mk (OddAccess.beta r) ▷ M.neg) ▷ (a₀ ▷ e) := congrArg _ (cancel d A₀ e a₀ along)
      _ = _ := by rw [←Path.Homotopic.Quotient.trans_assoc,M.span]
  · simpa only [rev_trans,Path.Homotopic.Quotient.trans_assoc] using
      (congrArg (fun k=> M.neg ▷ k ▷ M.neg.symm) atNeg).trans M.negative
  · simpa only [rev_trans,Path.Homotopic.Quotient.trans_assoc] using
      (congrArg (fun k=> M.pos ▷ k ▷ M.pos.symm) atPos).trans M.positive

def CompactComparison.marking (hr : r≠0) : IntrinsicCut A :=
  M.comparison.intrinsic hr M.comparison.essential

theorem CompactComparison.crossing (hr : r≠0) : (M.marking hr).cut.crossing=
    (circuit A (connected_of_compact M.map) (openSpan A (connected_of_compact M.map) a))⁻¹ :=
  M.comparison.stable hr M.comparison.essential

open SurgerySpan RecognizedTower Labels
variable {I : Type} (labels : I→MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i))
  (q : S.carrier) (hq : q∉AnnularCut.removed A.cylinder A.cutoff.d)
  (hr : r≠0) (i : I) (ε : ℤˣ)
  (leaf : Loops _ (A.cutoff.normalCircle 1) ≃* (labels i).carrier)
  (positive : leaf (meridian A.cutoff.normalCircle 1)=(labels i).mark.meridian)
  (longitude : (leaf (Seed.BasedDiskGroup.toCenter A.cutoff (A.framed.constantLongitude 1)))⁻¹=(knots i).longitude^(ε:ℤ))

/-- A surgery entry with all surface-group data computed from the
marked compact comparison. The two remaining group equations mark the knot. -/
def CompactComparison.site : MarkedSite labels knots q :=
  ⟨A,M.marking hr,hq,i,ε,leaf,positive,longitude⟩

/-- Build the chronological link from a free homotopy of the actual
following circle to the closed radial crossing and reversed spanning arc. -/
theorem CompactComparison.linked (N : MarkedSite labels knots q)
    (next :
      let s:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core N.site.cylinder)
      let b:=circuit A (connected_of_compact M.map) (openSpan A (connected_of_compact M.map) a)
      freeClass s=freeClass (toPathClass b) ∨ freeClass s=freeClass (toPathClass b⁻¹)) :
    (M.site labels knots q hq hr i ε leaf positive longitude).Linked N :=
  ArcMarked.linked _ N (openSpan A (connected_of_compact M.map) a) rfl next

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.comparison
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.marking
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.crossing
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.site
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.linked
