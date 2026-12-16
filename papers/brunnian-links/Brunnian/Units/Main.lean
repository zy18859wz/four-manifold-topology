module

public import Brunnian.Partner.Main
public import Brunnian.Units.Join
public import Brunnian.Units.Coordinates
public import Brunnian.Units.Uniqueness
public import Brunnian.Units.Transport
public import Brunnian.Units.CyclicBoundary

/-!
# Inverses under oriented connected sum

The direction from an inverse uses only (ii) → (iii) in Theorem 2.1.
The converse compresses the standard interior directly, then changes
the first marking in the partner diagram. All connected sums here use
ball charts in the ambient manifolds and pointwise boundary gluing.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

namespace KnotUnits
open Partner

/-- Common geometric inputs. Neither direction requires a particular
example of a two-knot or an existence result for exotic manifolds. -/
structure UnitGeometry : Prop where
  round : RoundInputs
  moving : RelativeMotion
  paste : RelativePaste
  collar : AbsorbOpenTube
  product : ProductInputs

/-- Classical facts used in the forward direction in addition to
Theorem 2.1. The parametrized disk theorem also enters the converse. -/
structure UnitInputs : Prop where
  geometry : UnitGeometry
  regroup : RegroupingInputs
  pairMotion : PairMotion
  pairPaste : PairPaste
  neighborhoods : NeighborhoodMotion
  disks : SphereDisks

theorem UnitInputs.independence (U : UnitInputs) : SumIndependence :=
  sum_independence U.geometry.round U.pairMotion U.pairPaste

variable {X B P : Four} {ν : V → V}

/-- The exterior comparison for compatible cuts in two arbitrary closed
smooth ambient manifolds. The knot on the output must be smooth across
the glued circle. The diffeomorphism matches the two joined spheres. -/
theorem sum_pair_comparison_closed (r : RoundInputs) (std : HandleFacts)
    (m : RelativeMotion) (p : RelativePaste) (f : FillingTheorem)
    (t : PairMotion) (a : PairPaste)
    {Y Z : Four} {K : Tubed X} {L : Tubed Y} (cx : X.Closed) (cy : Y.Closed)
    (cz : Z.Closed) (S : SumDiagram X.pts Y.pts Z.pts) (o : OrientedSum K L S)
    (smooth : SmoothCore (joined K L S) Z.pts)
    (cp : P.Compact) (G : PairDiagram K.ext L.ext K.mark L.mark P) :
    ∃ (W : Four) (T : Tubed W), W.Closed ∧ Diffeomorphic P.pts T.ext.pts ∧
      ∃ d, IsDiff d Z.pts W.pts ∧ d '' (joined K L S) = T.knot := by
  obtain ⟨W,T,D,cw,e,hd,he,eq⟩ :=
    sum_with_product r std m p f cx cy K.compact L.compact cp K.capping L.capping G
  have hc : SmoothCore (joined K L D) W.pts := by rw [eq]; exact T.smooth_core
  obtain ⟨d,ed,matchCore⟩ := compare_oriented_sums r t a cx cy cz cw S D o
    ⟨hd.oriented,he.oriented⟩ smooth hc
  exact ⟨W,T,cw,e,d,ed,matchCore.trans eq⟩

/-- The compact exteriors of both summands receive meridian
isomorphisms and embed essentially into the open standard handle.
We keep the given orientations and the given ambient sum diagram. -/
theorem factors_of_unknotted_sum (G : UnitGeometry) (P : PartnerInputs)
    (ind : SumIndependence) (m : NeighborhoodMotion)
    {K L : Tubed X} (hx : X.pts = sphere 4)
    {D : SumDiagram X.pts X.pts X.pts} (sense : SameSense K L)
    (o : OrientedSum K L D) (hu : Bounds (joined K L D) X.pts) :
    (BoundaryIso K.ext ∧ IntoHandle K.ext) ∧ (BoundaryIso L.ext ∧ IntoHandle L.ext) := by
  have cx := G.round.closed hx
  have left := leftAnnulusFacts P.standard P.openInteriors P.excision
  have right := rightAnnulusFacts P.standard P.openInteriors P.excision
  obtain ⟨Q,cq,⟨F⟩⟩ := product_exists P.standard P.filling P.collars right
    K.compact L.compact K.marking L.marking
  obtain ⟨W,T,_,eq,d,ed,hd⟩ := sum_pair_comparison G.round P.standard G.moving G.paste
    P.filling ind hx sense cx D o hu.smooth_core cq F
  have hw : Diffeomorphic W.pts (sphere 4) := by
    rw [← hx]
    exact Diffeomorphic.symm ⟨_,ed⟩
  have hb : Bounds T.knot W.pts := hd ▸ hu.map ed.toIsEmb
  have he := T.standard_of_unknotted G.round m hw hb
  obtain ⟨C,i,hc,hi⟩ := K.model_face
  obtain ⟨C',j,hc',hj⟩ := L.model_face
  exact ⟨first_factor P.standard P.excision G.product left F (eq.trans he) K.compact
    i hc hi,
    second_factor P.standard P.excision G.product right F (eq.trans he) L.compact
    j hc' hj⟩

theorem intoHandle_of_inverse (G : UnitGeometry) (P : PartnerInputs)
    (ind : SumIndependence) (m : NeighborhoodMotion)
    (K : Tubed X) (hx : X.pts = sphere 4) (h : HasInverse K) :
    BoundaryIso K.ext ∧ IntoHandle K.ext := by
  obtain ⟨L,D,sense,o,hu⟩ := h
  exact (factors_of_unknotted_sum G P ind m hx sense o hu).1

theorem standard_complements_of_unknotted_sum (G : UnitGeometry) (R : RegroupingInputs)
    (ind : SumIndependence) (m : NeighborhoodMotion)
    {K L : Tubed X} (hx : X.pts = sphere 4)
    {D : SumDiagram X.pts X.pts X.pts} (sense : SameSense K L)
    (o : OrientedSum K L D) (hu : Bounds (joined K L D) X.pts) :
    Diffeomorphic K.complement cylinder ∧ Diffeomorphic L.complement cylinder := by
  obtain ⟨⟨b,e⟩,⟨b',e'⟩⟩ := factors_of_unknotted_sum G R.partner ind m hx sense o hu
  have h (T : Tubed X) (u : BoundaryIso T.ext) (v : IntoHandle T.ext) :=
    (T.complement_interior G.collar G.round.capFace (G.round.closed hx)).trans
      (standardInterior_of_intoHandle R T.compact u v)
  exact ⟨h K b e,h L b' e'⟩

theorem standard_of_inverse (G : UnitGeometry) (R : RegroupingInputs)
    (ind : SumIndependence) (m : NeighborhoodMotion)
    (K : Tubed X) (hx : X.pts = sphere 4) (h : HasInverse K) :
    Diffeomorphic K.complement cylinder := by
  obtain ⟨bd,e⟩ := intoHandle_of_inverse G R.partner ind m K hx h
  exact (K.complement_interior G.collar G.round.capFace (G.round.closed hx)).trans
    (standardInterior_of_intoHandle R K.compact bd e)

/-- The product coordinates agree on a common ball and both cutting
charts have exactly the stereographic germs. The punctures are glued
as for the general oriented sum. -/
def FixedInverse (K : Tubed X) : Prop :=
  ∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts), Aligned K L ∧
    FixedBall 1 K D.leftBall ∧ FixedBall (-1) L D.rightBall ∧
    Bounds (joined K L D) X.pts

theorem FixedInverse.forget {K : Tubed X} (h : FixedInverse K) : HasInverse K := by
  obtain ⟨L,D,s,l,r,e⟩ := h
  exact ⟨L,D,s.sense,⟨l.oriented,r.oriented⟩,e⟩

/-- A marked partner with product H determines a knot in a closed
four-manifold Y. Only after recognizing the capped product as the
standard pair do we conclude that Y is the standard sphere. -/
theorem fixed_inverse_of_partner (r : RoundInputs) (std : HandleFacts) (mov : RelativeMotion)
    (p : RelativePaste) (f : FillingTheorem) (lp : HandleExtension) (m : SphereDisks)
    (K : Tubed X) (hx : X.pts = sphere 4) (cb : B.Compact)
    (D : PairDiagram K.ext B K.mark ν P) (he : Diffeomorphic P.pts handle) :
    FixedInverse K := by
  obtain ⟨Y,L,cy,⟨C⟩⟩ := cap_marked r std f cb D.rightMark
  have cp : P.Compact := by
    obtain ⟨_,e⟩ := he.symm
    unfold Body.Compact
    rw [← e.image]
    exact std.compact.image_of_continuousOn e.smooth.continuousOn
  obtain ⟨Z,T,S,cz,hp,hl,hr,core⟩ := sum_with_product r std mov p f
    (r.closed hx) cy K.compact cb cp K.capping C D
  obtain ⟨hz,hb⟩ := T.unknotted_of_standard r std p lp cz (hp.symm.trans he)
  rw [← hx] at hz
  have hy := (right_ambient r p m hx cy cz S).trans hz
  obtain ⟨J,g,hg,hj,sense⟩ := align_on_ball r std mov m hx K L hy
  obtain ⟨q,hq⟩ := hz
  obtain ⟨E,o₁,o₂,eq⟩ := transport_sum_fixed S hl hr hg hj hq
  refine ⟨J,E,sense,o₁,o₂,?_⟩
  rw [eq,core]
  exact hb.map hq.toIsEmb

/-- The reverse implication needs neither regrouping of the triple
product nor the connected-sum independence theorem. -/
theorem fixed_inverse_of_standard (G : UnitGeometry) (P : PartnerInputs)
    (lp : HandleExtension) (m : SphereDisks) (K : Tubed X) (hx : X.pts = sphere 4)
    (h : Diffeomorphic K.complement cylinder) : FixedInverse K := by
  have interior := (K.complement_interior G.collar G.round.capFace (G.round.closed hx)).symm.trans h
  have e := intoHandle_of_standard_interior P.standard G.product interior
  obtain ⟨u⟩ := cyclic_of_intoHandle P.standard G.product e
  have bd := K.boundary_of_cyclic P.excision hx u
  obtain ⟨B,Q,μ,ν,cb,_,_,_,⟨D⟩,hq⟩ := partner P K.compact bd e
  obtain ⟨_,_,⟨F⟩⟩ := change_first_marking P.standard P.tubes lp
    (leftAnnulusFacts P.standard P.openInteriors P.excision) D K.marking
  exact fixed_inverse_of_partner G.round P.standard G.moving G.paste P.filling lp m K hx cb F hq

theorem inverse_of_partner (r : RoundInputs) (std : HandleFacts) (mov : RelativeMotion)
    (p : RelativePaste) (f : FillingTheorem) (lp : HandleExtension) (m : SphereDisks)
    (K : Tubed X) (hx : X.pts = sphere 4) (cb : B.Compact)
    (D : PairDiagram K.ext B K.mark ν P) (he : Diffeomorphic P.pts handle) :
    HasInverse K :=
  (fixed_inverse_of_partner r std mov p f lp m K hx cb D he).forget

theorem inverse_of_standard (G : UnitGeometry) (P : PartnerInputs)
    (lp : HandleExtension) (m : SphereDisks) (K : Tubed X) (hx : X.pts = sphere 4)
    (h : Diffeomorphic K.complement cylinder) : HasInverse K :=
  (fixed_inverse_of_standard G P lp m K hx h).forget

end KnotUnits

open KnotUnits

/-- Theorem 2.4 for a smooth two-knot with normal coordinates. The
criterion involves its literal open complement in the standard sphere. -/
theorem theorem_2_4 (U : UnitInputs) {X : Four} (K : Tubed X) (hx : X.pts = sphere 4) :
    HasInverse K ↔ Diffeomorphic K.complement cylinder :=
  ⟨standard_of_inverse U.geometry U.regroup U.independence U.neighborhoods K hx,
    inverse_of_standard U.geometry U.regroup.partner U.regroup.extension U.disks K hx⟩

/-- The criterion, hence also the existence of an inverse, is independent
of both knot orientation and tube coordinates. -/
theorem inverse_orientation_independent (U : UnitInputs) {X : Four}
    {K L : Tubed X} (hx : X.pts = sphere 4) (same : K.knot = L.knot) :
    HasInverse K ↔ HasInverse L := by
  rw [theorem_2_4 U K hx,theorem_2_4 U L hx,Tubed.complement,Tubed.complement,same]

/-- The same theorem for an arbitrary smooth sphere embedding, without
assuming it has already been equipped with normal coordinates. The
restriction to the zero section agrees with the given parametrization. -/
theorem theorem_2_4_embedding (U : UnitInputs) (links : LinkInputs) {e : V → V}
    (he : IsEmb e (sphere 2) (sphere 4)) :
    (∃ (X : Four) (K : Tubed X), X.pts = sphere 4 ∧
      EqOn (K.tube ∘ Stereo.span) e (sphere 2) ∧ HasInverse K) ↔
    Diffeomorphic (sphere 4 \ e '' sphere 2) cylinder := by
  constructor
  · rintro ⟨X,K,hx,hk,inv⟩
    have h := (theorem_2_4 U K hx).mp inv
    rw [Tubed.complement,hx,knot_of_coordinates hk] at h
    exact h
  · intro h
    obtain ⟨X,hx,_⟩ := U.geometry.round.sphereModel
    obtain ⟨K,hk⟩ := tube_of_embedding links U.geometry.round hx he
    refine ⟨X,K,hx,hk,(theorem_2_4 U K hx).mpr ?_⟩
    rw [Tubed.complement,hx,knot_of_coordinates hk]
    exact h

end Brunnian
