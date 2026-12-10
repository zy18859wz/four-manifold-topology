import ActualFramedHistory
import EvenFirstSmooth
import OddFirstSmooth
import EmbeddedSurfaces.Surface.FillTransport
import EmbeddedSurfaces.Geometry.RimHistoryHNN

/-! Actual finite rim sites on the signed smooth parity curve and the
transported filling graph, conditional on transitivity of nonseparating
circle images on this smooth parameter surface. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History RimIncidence MarkedAnnulusPaths CollaredCircle PageBoundary ProductMarking
variable {g : ℕ} {hg : 0<g} {head : Band g} (F : Family hg head)
  (o : Orientation 2 (surface g)) (k : Fin (2*g) → LongArc)
  (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i))

/-- Each chosen band supplies an actual, zero-character-framed surgery
site for the corresponding long knot. -/
def Family.site (i : Fin (2*g)) : Site (orientedSurface g o) :=
  FramedSite.site ⟨(F.band i).chart,(F.band i).onto,k i,s i,T i⟩

theorem Family.first_site : (F.site o k s T (first hg)).annulus=head.chart :=
  congrArg Band.chart F.first_chart

theorem Family.eligible (i : Fin (2*g)) :
    let c := AnnularCut.core (F.site o k s T i).cylinder
    IsPathConnected (range c)ᶜ ∧ Injective (onLoops c 1) :=
  ⟨F.nonseparating i,F.faithful i⟩

def Family.sites : List (Site (orientedSurface g o)) := (List.finRange (2*g)).map (F.site o k s T)

def Band.ofRealization {β : C(Cylinder,surface g)} {d : ℝ} (M : Realization β d) : Band g := ⟨M.chart,M.onto⟩

/-- For positive even genus, the very first annulus of the filling
system has the original based signed smooth-core turn. -/
theorem even (r : ℕ) (hr : 0<r) (tr : Transitive (2*r)) (d : ℝ) (hd : 0<d) :
    ∃ (M : Realization (EvenFirstSmooth.strip r hr) d) (F : Family (show 0<2*r by omega) (Band.ofRealization M)),
      let x := Horizontal.upper (2*r) (south (2*r))
      let c := (F.band (first (show 0<2*r by omega))).core
      ∃ p : Path x (c 1), toLoop (.mk p ▷ .mk (Cutoff.turn.map c.continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
        EvenFirstWord.candidate r hr := by
  obtain ⟨M,_,_,conn,p,signed⟩:=EvenFirstSmooth.first r hr d hd
  obtain ⟨F⟩:=of_transitive (show 0<2*r by omega) tr (Band.ofRealization M) conn
  refine ⟨M,F,?_⟩
  dsimp only
  rw [F.first_chart]
  exact ⟨p,signed⟩

/-- The first chart in odd genus realizes the positive product-disk circuit,
including its access to the upper south basepoint. -/
theorem odd (r : ℕ) (tr : Transitive (2*r+1)) (d : ℝ) (hd : 0<d) :
    ∃ (M : Realization (OddFirstSmooth.strip r) d) (F : Family (show 0<2*r+1 by omega) (Band.ofRealization M)),
      let x := Horizontal.upper (2*r+1) (south (2*r+1))
      let c := (F.band (first (show 0<2*r+1 by omega))).core
      ∃ p : Path x (c 1), toLoop (.mk p ▷ .mk (Cutoff.turn.map c.continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
        toLoop (.mk (OddProductDisk.circuit r)) := by
  obtain ⟨M,_,_,conn,p,signed⟩:=OddFirstSmooth.first r d hd
  obtain ⟨F⟩:=of_transitive (show 0<2*r+1 by omega) tr (Band.ofRealization M) conn
  refine ⟨M,F,?_⟩
  dsimp only
  rw [F.first_chart]
  exact ⟨p,signed⟩

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.Family.eligible
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.even
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.odd
