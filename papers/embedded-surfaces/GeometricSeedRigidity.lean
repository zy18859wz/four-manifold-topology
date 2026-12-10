import GeometricRigidity
import SeedAbsence

/-! Transport the verified first curve across an identification of the actual
based surface group with either algebraic parity presentation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.ParitySeed
open RecognizedTower SurgerySpan
variable {P Q : Type*} [Group P] [Group Q]

def pullState (A : State Q) (e : P ≃* Q) : State P :=
  { A with pushOff := A.pushOff.comp e.toMonoidHom }

theorem Initial.pull {A : State Q} {d : Q} (a : Initial A d) (e : P ≃* Q) :
    Initial (pullState A e) (e.symm d) := by
  let n := a.normal
  refine ⟨⟨n.faithful.comp e.injective,fun x => n.derived (e x),fun x => n.central (e x),n.torsionFree⟩,?_,?_⟩
  · intro K k
    simpa [pullState] using a.carrier K k
  · intro h hr
    have le : (pullState A e).pushOff.range ≤ A.pushOff.range := by
      rintro y ⟨x,rfl⟩; exact ⟨e x,rfl⟩
    obtain ⟨v,hv⟩ := a.reflects h (by simpa [pullState] using hr.trans le)
    refine ⟨e.symm v,?_⟩
    simpa [pullState] using hv
end EmbeddedSurfaces.ParitySeed

namespace EmbeddedSurfaces.Geometry.RealizedRigidity
open OAI.AlgebraicTopology.VanKampen Labels RecognizedTower SurgerySpan ParitySeed
variable {X : ClosedOriented 4} (F : SurfaceIn X) (p : F.surface.carrier) (T : ProductTube F.parametrization)
variable {I Q : Type} [Group Q] (labels : I → MarkedGroup.{0}) {A : State.{0} Q} {d : Q}

/-- Apply either explicit parity model via the chosen identification of the
based surface group. No first-curve transporter or reflection premise remains
once even_initial or odd_initial is used. -/
theorem tests_of_seed (initial : Initial A d) (e : P F p ≃* Q)
    {start : List (CurveClass F.surface)} {c : CurveClass F.surface}
    (nodup : (start ++ [c]).Nodup) (chain : (start ++ [c]).IsChain (MeetOnce F.surface))
    (ns : ∀ v ∈ start ++ [c], Nonseparating F.surface v)
    (fin : (stabilizer F.surface (start ++ [c]) : Set (MappingClass F.surface)).Finite)
    (detect : DualDetection F.surface) (simple : SimpleIsotopy F.surface) :
    ∃ D : List (BasedCurve F.surface p), ∃ tail : List (CurveClass F.surface),
      (D.map fun x => x.cls) = start ++ [c] ++ tail ∧
      (D.map fun x => x.cls).Nodup ∧ (D.map fun x => x.cls).IsChain (MeetOnce F.surface) ∧
      ∀ (l : List (Entry I (P F p))) (_knots : ∀ i, KnotDatum (labels i)),
        (∀ x ∈ D, ∃ f ∈ l, f.cut.curve = x.element) →
        (∀ f ∈ l.head?, e f.cut.curve = d) → l.IsChain (fun f h => Follows f.cut h.cut) →
        (l.map Entry.label).Nodup → DistinctLabels labels → (∀ i, Absent A.toMarkedGroup (labels i)) →
        ∃ z : State.{0} (P F p), Nonempty (History (pullState A e) labels z (l.map Entry.record)) ∧
          ∀ J : E F p T ≃* z.carrier, J (Boundary.meridian T.boundary p) = z.mark.meridian →
          (∀ x, J (Boundary.sectionHom T.boundary p x) = z.pushOff x) → BoundaryComparison F p T →
          topExtendable F = ⊥ ∧ smoothExtendable F = ⊥ := by
  obtain ⟨D,t,hd,hn,hc,go⟩ := finite_tests F p T labels nodup chain ns fin detect simple
  refine ⟨D,t,hd,hn,hc,?_⟩
  intro l knots incl first adj unique dist abs
  let b := initial.pull e
  exact go l _ b.normal knots incl (fun f hf => b.ready labels knots f (e.eq_symm_apply.mpr (first f hf))) adj unique dist abs

/-- The conclusion for a fixed presentation of the actual based surface group.
The chronological cut and final marked exterior identification remain geometric
inputs. The exclusion of later labels from the parity seed is already proved. -/
def MarkedTests (e : P F p ≃* Q) (a : State.{0} Q) (firstCurve : Q) : Prop :=
  ∀ {start : List (CurveClass F.surface)} {c : CurveClass F.surface},
    (start ++ [c]).Nodup → (start ++ [c]).IsChain (MeetOnce F.surface) →
    (∀ v ∈ start ++ [c], Nonseparating F.surface v) →
    (stabilizer F.surface (start ++ [c]) : Set (MappingClass F.surface)).Finite →
    DualDetection F.surface → SimpleIsotopy F.surface →
    ∃ D : List (BasedCurve F.surface p), ∃ tail : List (CurveClass F.surface),
      (D.map fun x => x.cls) = start ++ [c] ++ tail ∧
      (D.map fun x => x.cls).Nodup ∧ (D.map fun x => x.cls).IsChain (MeetOnce F.surface) ∧
      ∀ (l : List (Entry I (P F p))) (_knots : ∀ i, KnotDatum (labels i)),
        (∀ x ∈ D, ∃ f ∈ l, f.cut.curve = x.element) →
        (∀ f ∈ l.head?, e f.cut.curve = firstCurve) →
        l.IsChain (fun f h => Follows f.cut h.cut) → (l.map Entry.label).Nodup →
        DistinctLabels labels →
        ∃ z : State.{0} (P F p), Nonempty (History (pullState a e) labels z (l.map Entry.record)) ∧
          ∀ J : E F p T ≃* z.carrier, J (Boundary.meridian T.boundary p) = z.mark.meridian →
          (∀ x, J (Boundary.sectionHom T.boundary p x) = z.pushOff x) → BoundaryComparison F p T →
          topExtendable F = ⊥ ∧ smoothExtendable F = ⊥

private theorem markedTests (initial : Initial A d) (e : P F p ≃* Q)
    (exclude : (∀ i, KnotDatum (labels i)) → ∀ i, Absent A.toMarkedGroup (labels i)) :
    MarkedTests F p T labels e A d := by
  intro start c nodup chain ns fin detect simple
  obtain ⟨D,tail,he,hn,hc,go⟩ := tests_of_seed F p T labels initial e nodup chain ns fin detect simple
  exact ⟨D,tail,he,hn,hc,fun l knots cover first follows distinct pairwise =>
    go l knots cover first follows distinct pairwise (exclude knots)⟩

open Alexander SeedDiskCentralizer VerticalSeed

/-- Geometric tests with the even parity group, the specified first crossing,
and no marked-label exclusion assumption on the seed. -/
theorem even_tests (r : ℕ) {D : EvenIndex r → Type} [∀ i, Group (D i)]
    [∀ i, IsMulTorsionFree (D i)] (marks : ∀ i, Marking (D i))
    (per : ∀ i, Peripheral (marks i)) (zero : ∀ i, (per i).longitude ∈ commutator (D i))
    {k : MarkedGroup.{0}} (kn : KnotDatum k)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (other : ∀ i, PreliminarySpectrum.Different k (labels i))
    (e : P F p ≃* DoubleEmbedding.Double (evenC r)) :
    MarkedTests F p T labels e (state (evenSurface r marks per zero kn)) (evenWord r) :=
  markedTests F p T labels (even_initial r marks per zero kn) e
    (fun knots i => even_absent r marks per zero kn _ (knots i) cent (other i))

/-- Geometric tests with the odd parity group and its based stable letter.
In this presentation the first vertical attachment is on the single disk longitude. -/
theorem odd_tests (r : ℕ) {D : FreeBoundary.Letter (r+1) → Type} [∀ i, Group (D i)]
    [∀ i, IsMulTorsionFree (D i)] (marks : ∀ i, Marking (D i))
    (per : ∀ i, Peripheral (marks i)) (zero : ∀ i, (per i).longitude ∈ commutator (D i))
    {k k₂ : MarkedGroup.{0}} (kn : KnotDatum k) (kn₂ : KnotDatum k₂)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (mal : SeamTransport.Malnormal (Rim.oldEdge (marks .c) (per .c).longitude (per .c).commutes).range)
    (other : ∀ i, PreliminarySpectrum.Different k (labels i))
    (other₂ : ∀ i, PreliminarySpectrum.Different k₂ (labels i))
    (e : P F p ≃* OddDouble.Surface (oddC r) (oddW r)) :
    MarkedTests F p T labels e (state (oddSurface r kn kn₂ marks per zero)) HNNExtension.t :=
  markedTests F p T labels (odd_initial r kn kn₂ marks per zero) e
    (fun knots i => odd_absent r marks per zero kn kn₂ _ (knots i) cent mal (other i) (other₂ i))

/-- Source-order geometric tests. The first edge is generated by (H c)⁻¹,
the second by c, and the oriented initial crossing is the HNN stable letter. -/
theorem odd_tests_v2 (r : ℕ) {D : FreeBoundary.Letter (r+1) → Type} [∀ i, Group (D i)]
    [∀ i, IsMulTorsionFree (D i)] (marks : ∀ i, Marking (D i))
    (per : ∀ i, Peripheral (marks i)) (zero : ∀ i, (per i).longitude ∈ commutator (D i))
    {k k₂ : MarkedGroup.{0}} (kn : KnotDatum k) (kn₂ : KnotDatum k₂)
    (cent : ∀ i, ∀ x : D i, x ≠ 1 → ∀ y z : D i, Commute y x → Commute z x → Commute y z)
    (mal : SeamTransport.Malnormal (Rim.oldEdge (marks .c) (per .c).longitude (per .c).commutes).range)
    (other : ∀ i, PreliminarySpectrum.Different k (labels i))
    (other₂ : ∀ i, PreliminarySpectrum.Different k₂ (labels i))
    (e : P F p ≃* OddDouble.Surface (oddW r) (oddC r)) :
    MarkedTests F p T labels e (state (oddSurfaceV2 r kn kn₂ marks per zero)) HNNExtension.t :=
  markedTests F p T labels (odd_initial_v2 r kn kn₂ marks per zero) e
    (fun knots i => odd_absent_v2 r marks per zero kn kn₂ _ (knots i) cent mal (other i) (other₂ i))

end EmbeddedSurfaces.Geometry.RealizedRigidity

#print axioms EmbeddedSurfaces.Geometry.RealizedRigidity.even_tests
#print axioms EmbeddedSurfaces.Geometry.RealizedRigidity.odd_tests

#print axioms EmbeddedSurfaces.Geometry.RealizedRigidity.odd_tests_v2
