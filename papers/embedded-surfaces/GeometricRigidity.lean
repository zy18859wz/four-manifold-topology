import SurgerySequence
import EmbeddedSurfaces.Geometry.NormalIsotopy
import EmbeddedSurfaces.Surface.LabelRecovery

/-! The homomorphism of a real embedded pair, the inductively constructed
presentation, and the surface mapping class act on the same based labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.RealizedRigidity
open OAI.AlgebraicTopology.VanKampen Labels RecognizedTower SurgerySpan

variable {X : ClosedOriented 4} (F : SurfaceIn X) (p : F.surface.carrier)
  (T : ProductTube F.parametrization)

abbrev P := Loops F.surface.carrier p
abbrev E := Loops (OpenComplement F.parametrization) (T.boundary (p,1))

/-- Geometric input for all ambient homeomorphisms of the embedded pair:
normal-bundle alignment by a relative ambient isotopy, positive on one fiber. -/
def BoundaryComparison : Prop :=
  ∀ (h : positive X × positive F.surface), h ∈ compatible F →
    ∃ (J : ProductTube.RelativeIsotopy F) (v : C(F.surface.carrier × Circle,Circle)),
      Nonempty ((Boundary.fiberMap p v).Homotopy (ContinuousMap.id Circle)) ∧
      ∀ u : F.surface.carrier × Circle, J.stage 1 (h.1.val (T.chart (u.1,u.2.val))) =
        T.chart (h.2.val u.1,(v u).val)

variable {I : Type} (labels : I → MarkedGroup.{0})

/-- After choosing the test curves, explicit cut data build the terminal group.
An identification of its meridian and surface homomorphism with those of the
actual embedding then yields both mapping-class conclusions. -/
theorem finite_tests {start : List (CurveClass F.surface)} {c : CurveClass F.surface}
    (nodup : (start ++ [c]).Nodup) (chain : (start ++ [c]).IsChain (MeetOnce F.surface))
    (ns : ∀ d ∈ start ++ [c],Nonseparating F.surface d)
    (fin : (stabilizer F.surface (start ++ [c]) : Set (MappingClass F.surface)).Finite)
    (detect : DualDetection F.surface) (simple : SimpleIsotopy F.surface) :
    ∃ D : List (BasedCurve F.surface p), ∃ tail : List (CurveClass F.surface),
      (D.map fun d => d.cls) = start ++ [c] ++ tail ∧
      (D.map fun d => d.cls).Nodup ∧ (D.map fun d => d.cls).IsChain (MeetOnce F.surface) ∧
      ∀ (entries : List (Entry I (P F p))) (seed : State.{0} (P F p)) (n : Normalized seed)
        (knots : ∀ i, KnotDatum (labels i)),
        (∀ d ∈ D, ∃ e ∈ entries, e.cut.curve = d.element) →
        (∀ e ∈ entries.head?, Ready labels n e) →
        entries.IsChain (fun e f => Follows e.cut f.cut) → (entries.map Entry.label).Nodup →
        DistinctLabels labels → (∀ i, Absent seed.toMarkedGroup (labels i)) →
        ∃ z : State.{0} (P F p), Nonempty (History seed labels z (entries.map Entry.record)) ∧
          ∀ J : E F p T ≃* z.carrier, J (Boundary.meridian T.boundary p) = z.mark.meridian →
          (∀ x, J (Boundary.sectionHom T.boundary p x) = z.pushOff x) → BoundaryComparison F p T →
          topExtendable F = ⊥ ∧ smoothExtendable F = ⊥ := by
  obtain ⟨D,tail,eqn,hn,hc,_,_,test⟩ := finite_rigidity_tests F p start c nodup chain ns fin detect simple
  refine ⟨D,tail,eqn,hn,hc,?_⟩
  intro entries seed n knots recorded first adj unique pairs absent
  obtain ⟨z,⟨hist⟩,zn⟩ := assemble labels n knots entries first adj unique
  refine ⟨z,⟨hist⟩,?_⟩
  intro J jm jr compare
  let χ := z.mark.character.comp J.toMonoidHom
  have pos : χ (Boundary.meridian T.boundary p) = .ofAdd 1 := (congrArg z.mark.character jm).trans z.mark.positive
  have derived : (Boundary.sectionHom T.boundary p).range ≤ commutator _ := by
    rintro _ ⟨x,rfl⟩
    rw [← map_commutator_of_surjective (f := J.symm.toMonoidHom) J.symm.surjective]
    exact ⟨z.pushOff x,zn.derived x,(congrArg J.symm (jr x)).symm.trans (J.symm_apply_apply _)⟩
  apply test
  intro h hh
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) F.surface.carrier
  letI : PathConnectedSpace F.surface.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let δ : Arrow p (h.2.val p) := .mk (PathConnectedSpace.somePath _ _)
  let A := complementHomeomorph h.1.val h.2.val hh
  obtain ⟨Jt,v,⟨orientation⟩,bundle⟩ := compare h hh
  obtain ⟨a,hm,hs⟩ := T.normalized_of_isotopy h hh p δ Jt v orientation bundle χ pos derived
  let Φ := Based.equivalence A a
  let Ψ := (J.symm.trans Φ).trans J
  have mark : Ψ z.mark.meridian = z.mark.meridian := by
    change J (Φ (J.symm z.mark.meridian)) = _
    rw [← jm,J.symm_apply_apply,show Φ _ = _ from hm]
  have square (x : P F p) : Ψ (z.pushOff x) = z.pushOff (Based.equivalence h.2.val δ x) := by
    change J (Φ (J.symm (z.pushOff x))) = _
    rw [← jr,J.symm_apply_apply]
    exact (congrArg J (DFunLike.congr_fun hs x)).trans (jr _)
  refine ⟨δ,fun d hd => ?_⟩
  obtain ⟨e,he,eq⟩ := recorded d hd
  rw [← eq]
  exact hist.recover pairs absent n.faithful _ Ψ mark square (List.mem_map.mpr ⟨e,he,rfl⟩)

end EmbeddedSurfaces.Geometry.RealizedRigidity
