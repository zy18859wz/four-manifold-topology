import SmoothStripRealization
import EmbeddedSurfaces.Geometry.SeedHalfStrip
import EmbeddedSurfaces.Geometry.SeedAnnulusCoreImmersion
import EmbeddedSurfaces.Geometry.SeedFirstOddOutside

/-! The odd first curve on the actual surface, with a chosen smooth
annular chart, connected complement, and the signed four-edge itinerary
at the original southern basepoint. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
namespace EmbeddedSurfaces.Geometry.Seed.OddFirstSmooth
open RimIncidence PageBoundary ProductMarking MarkedAnnulusPaths CollaredCircle
variable (r : ℕ)
local notation "g" => 2*r+1
def strip := (FirstOddStrip.annulus r).comp HalfStrip.shift
variable {d : ℝ} (M : Realization (strip r) d)

/-- The homotopy preserves the sign of the positive turn. Its path at 1
supplies the marking at the southern upper basepoint. -/
def marking : (OddDiskTurn.boundary r).Homotopy (smoothCore M) :=
  (core_homotopy M 0).cast (ContinuousMap.ext (fun z => (HalfStrip.zero _ z).trans (FirstOddStrip.center r z))) rfl

theorem signed : ∃ p : Path (Horizontal.upper g (south g)) (smoothCore M 1),
    toLoop (.mk p ▷ .mk (Rim.Cutoff.turn.map (smoothCore M).continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
    toLoop (.mk (OddProductDisk.circuit r)) := by
  let h:=marking r M
  let w:=h.evalAt 1
  have e:=Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt h Rim.Cutoff.turn)
  simp only [Path.Homotopic.Quotient.mk_trans] at e
  have he : .mk w ▷ .mk (Rim.Cutoff.turn.map (smoothCore M).continuous) ▷ (Path.Homotopic.Quotient.mk w).symm=
      Path.Homotopic.Quotient.mk (Rim.Cutoff.turn.map (OddDiskTurn.boundary r).continuous) := by
    rw [← Path.Homotopic.Quotient.trans_assoc,e.symm]; simp [w]
  have cast {X : Type} [TopologicalSpace X] {a b y : X} (eqn : a=b) (w : Path a y) (q : Path y y) (f : Path a a)
      (hh : .mk w ▷ .mk q ▷ (Path.Homotopic.Quotient.mk w).symm=Path.Homotopic.Quotient.mk f) :
      toLoop (.mk (w.cast eqn.symm rfl) ▷ .mk q ▷ (Path.Homotopic.Quotient.mk (w.cast eqn.symm rfl)).symm)=
        toLoop (.mk (f.cast eqn.symm eqn.symm)) := by subst b; exact congrArg toLoop hh
  refine ⟨w.cast (OddDiskTurn.base r).symm rfl,?_⟩
  rw [←OddDiskTurn.based]
  exact cast (OddDiskTurn.base r) w _ _ he

theorem embedded : IsEmbedding (smoothCore M) :=
  (chartMap_open M).isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))

theorem smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ (smoothCore M) := by
  have h : ContMDiff Rim.annulusModel (𝓡 2) ∞ M.chart.symm := contMDiffOn_univ.mp (M.onto ▸ M.chart.contMDiffOn_invFun)
  exact h.comp (contMDiff_id.prodMk contMDiff_const)

theorem nonseparating (hd : 0<d) : IsPathConnected (range (smoothCore M))ᶜ :=
  CollaredCircle.connected M ((FirstOddStrip.embedding r).comp HalfStrip.shift_embedding) hd
    (HalfStrip.outside _ (FirstOddStrip.embedding r) (FirstOddStrip.outside r))

theorem away : Horizontal.upper g (south g)∉M.chart.source := by
  intro hx
  let p:=Horizontal.upper g (south g)
  let q:=M.chart p
  have e : strip r (1,0)=strip r (M.coord q) := by
    change (FirstOddStrip.annulus r).comp HalfStrip.shift (1,0)=_
    rw [HalfStrip.zero,FirstOddStrip.center,OddDiskTurn.base,←M.trace]
    exact (M.chart.left_inv hx).symm
  have eqn:=((FirstOddStrip.embedding r).comp HalfStrip.shift_embedding).injective e
  have lo:=(M.thin q).1
  have v:=congrArg (fun t : Cylinder => t.2.val) eqn
  change (0:ℝ) = (M.coord q).2.val at v
  linarith

/-- The four properties hold for the same marked smooth circle. -/
theorem first (d : ℝ) (hd : 0<d) : ∃ M : Realization (strip r) d,
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (smoothCore M) ∧
    Horizontal.upper g (south g)∉M.chart.source ∧ IsPathConnected (range (smoothCore M))ᶜ ∧
    ∃ p : Path (Horizontal.upper g (south g)) (smoothCore M 1),
      toLoop (.mk p ▷ .mk (Rim.Cutoff.turn.map (smoothCore M).continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
      toLoop (.mk (OddProductDisk.circuit r)) := by
  obtain ⟨M⟩:=SmoothStrip.realization (strip r) ((FirstOddStrip.embedding r).comp HalfStrip.shift_embedding)
    (HalfStrip.open_inner _ (FirstOddStrip.embedding r) (FirstOddStrip.open_middle r)) d hd
  exact ⟨M,CollaredCircle.smoothEmbedding M,away _ M,nonseparating _ M hd,signed _ M⟩
end EmbeddedSurfaces.Geometry.Seed.OddFirstSmooth
#print axioms EmbeddedSurfaces.Geometry.Seed.OddFirstSmooth.signed
#print axioms EmbeddedSurfaces.Geometry.Seed.OddFirstSmooth.nonseparating
#print axioms EmbeddedSurfaces.Geometry.Seed.OddFirstSmooth.first
