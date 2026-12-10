import PhysicalReverseInduction
import PowerTransport
import ParitySeed

/-! The based physical power and reflection criteria initialize the recognized
tower for a standard marked cut. Two noncommuting loops are exhibited inside
the cut vertex. There is no assumption about the ambient centralizer of the
meridian or any subsequent surgery. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.PowerTransport

theorem cut_nonabelian {P G : Type*} [Group P] [Group G] (C : SurgerySpan.CutAt P)
    (ρ : P →* G) (faith : Injective ρ) : ∃ x y : P, ¬Commute (ρ x) (ρ y) := by
  let incl : FreeBoundary.SurfaceFree C.rank →* P := C.pres.symm.toMonoidHom.comp HNNExtension.of
  have inj : Injective (ρ.comp incl) := faith.comp (C.pres.symm.injective.comp
    (HNNExtension.of_injective (φ := (SurgerySpan.surfaceCut C.rank).glue)))
  let j : Fin C.rank := ⟨0,Nat.pos_of_ne_zero C.genus_pos⟩
  let x := FreeGroup.of (FreeBoundary.Letter.a j)
  let y := FreeGroup.of (FreeBoundary.Letter.b j)
  refine ⟨incl x,incl y,fun eqn => ?_⟩
  have comm : Commute x y := (commute_map_iff inj).mp eqn
  have diff : FreeBoundary.Letter.b j ≠ FreeBoundary.Letter.a j := by intro he; cases he
  exact diff (FreeGroup.mem_zpowers_of_iff.mp (FreeGroup.commute_of_iff.mp comm) (_,true) (by simp [y]))

end EmbeddedSurfaces.PowerTransport

namespace EmbeddedSurfaces.Geometry.Rim.History
open SurgerySpan RecognizedTower
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    (q : S.carrier) (n : B.NormalizedAt q)

theorem Embedded.initial_of_physical (faith : Injective (B.push q))
    (tf : IsMulTorsionFree (Exterior B q)) (C : CutAt (Loops S.carrier q))
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q C.curve))
    (reflection : CurveRecovery.reflectsCyclicConjugates (B.push q) C.curve) :
    ParitySeed.Initial (B.state q n) C.curve := by
  let N := B.state_normalized q n faith tf
  refine ⟨N,?_,reflection⟩
  intro K kn
  obtain ⟨central,injectiveLattice,transporter⟩ := clean
  obtain ⟨x,y,noncommuting⟩ := PowerTransport.cut_nonabelian C (B.push q) faith
  apply ProductRecognition.conditions_of_knot_facts
  · exact injectiveLattice
  · exact fun i j hj z hz => (transporter i j hj z).1.mp hz
  · exact N.derived _
  · exact ⟨_,_,(N.central x).symm,(N.central y).symm,noncommuting⟩
  · exact kn.centralizers
  · exact kn.nonsolvable

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.initial_of_physical
