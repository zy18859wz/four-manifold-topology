module

public import Brunnian.Library.Satellites
public import Brunnian.Association.Applications
public import Brunnian.Satellite.Sublinks
public import Brunnian.Links.One
public import Brunnian.Links.UnlinkExterior
public import Brunnian.Finite.Interior

/-!
# Section 3 and Theorem A

The trivial-axis implication is separate so that the standard-knot
case requires no hypothesis on the companion group. In the nontrivial
case the compact and both open models and the surgery are treated
simultaneously, with arbitrary tubular choices on the sublink.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Set Function Library KnotUnits

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting) (t : Surfaces)
    (a : AlexanderCharacter) (r : Rigidity)

include g s d t in
theorem single_surgery {α : Type} [Unique α] (D : LinkData α) :
    Spanned D.L (sphere 4) ↔ Diffeomorphic D.Y.pts product13 :=
  D.single_surgery (g.recognition s d t) SphereTopology.sphere_two SphereTopology.sphere_four g.cut

variable {ι : Type} [Finite ι] {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι}

include g s d t in
theorem proposition_3_1 (D : LinkData ι) (hb : D.HasBasis)
    {V : ι → Region} (hu : Spanned V (sphere 4)) :
    (Isotopic true (sphere 4) ∅ D.L V ↔ IsJ (Nat.card ι) D.Y) ∧
    (∀ J N : Four, IsJ (Nat.card ι) J → HomotopyFourSphere N → IsSum J.pts N.pts D.Y.pts →
      Diffeomorphic N.pts (sphere 4) ∧ Isotopic true (sphere 4) ∅ D.L V) :=
  proposition_3_1_sum g.replace (g.recognition s d t) D hb hu

include g t r in
/-- The topological conclusion for a cyclic companion. -/
theorem proposition_3_2_forward (c : SmoothCollars) (e : HandleExtension)
    (S : Satellite K w U D) (h : Nonempty (K.ext.π ≃* Zed)) : SatelliteTopology S :=
  S.topology (g.satellites t r c e) h

include g t a in
omit [Finite ι] in
/-- The group-theoretic converse is independent of topological rigidity. -/
theorem proposition_3_2_converse (c : SmoothCollars) (S : Satellite K w U D)
    (hw : w ≠ 1) (h : IsFreeGroup D.X.π) : Nonempty (K.ext.π ≃* Zed) :=
  S.cyclic_of_free (g.axes t c) g.surgery g.cut (g.meridians a) hw h

include g t a r in
theorem proposition_3_2 (c : SmoothCollars)
    (e : HandleExtension) (S : Satellite K w U D) :
    (Nonempty (K.ext.π ≃* Zed) → SatelliteTopology S) ∧
    (w ≠ 1 → IsFreeGroup D.X.π → Nonempty (K.ext.π ≃* Zed)) :=
  Brunnian.proposition_3_2 (g.satellites t r c e) (g.meridians a) S

include g s d t in
theorem proposition_3_3_i (c : CircleNeighborhoods) (S : Presented K w U D)
    (round : M.pts = sphere 4) {A : Set ι} (hw : retain A w = 1) :
    Isotopic true (sphere 4) ∅ (fun j : A => D.L j.val) (fun j => U.L j.val) :=
  S.trivial (g.recognition s d t) (g.avoidance d t s.germ c) (g.axes t s.collar) round hw

include g s d l t in
theorem proposition_3_3_ii (S : Presented K w U D) {A : Set ι}
    (hw : retain A w ≠ 1) (h : Hypothesis11 K)
    (L : LinkData A) (e : ∀ j : A, L.L j = D.L j.val) :
    Excluded L ∧ ∀ I : Four, I.pts = int4 L.X.pts → ¬ FitsJ I := by
  have q := S.nontrivial (g.recognition s d t) (g.axes t s.collar)
    (g.essential s d l) hw h L e
  exact ⟨q,fun _ => q.interior (t.links g.replace)⟩

include g s d l t in
theorem corollary_3_4 (S : Satellite K w U D) (h : Hypothesis11 K) (hw : w ≠ 1) :
    (∃ (i : Emb K.ext D.X) (j : Emb D.X D.O) (k : Emb D.X D.Y),
      i.f = id ∧ j.f = id ∧ IsDiff k.f D.X.pts (drill handle D.Y.pts D.v) ∧
      LeftInvOn D.p k.f D.X.pts ∧ CoverConclusion i w ∧
      CoverConclusion (j.comp i) w ∧ CoverConclusion (k.comp i) w) ∧
    ∀ I : Four, I.pts = int4 D.X.pts → ∃ i : Emb K.ext I, i.f = id ∧ CoverConclusion i w :=
  ⟨Brunnian.corollary_3_4 (g.essential s d l) (g.axes t s.collar)
    S h hw,
   fun _ => corollary_3_4_interior (g.essential s d l) (g.axes t s.collar)
    S h hw⟩

include g s d l t r in
/-- Open-axis version with independent tubular choices for the output. -/
theorem theorem_A (S : Presented K w U D) (h : Hypothesis11 K)
    (hm : 2 ≤ Nat.card ι) (hw : BrunnianWord w) : TheoremAConclusion D U :=
  theorem_A_presented (g.theoremA s d l t r) S h hm hw

include g s d l t r in
theorem exotic_links_exist (existsK : CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ D U : LinkData (Fin m), TheoremAConclusion D U :=
  Brunnian.exotic_links_exist (g.theoremA s d l t r) (Disks.standard_signs g.disks)
    existsK m hm

end Brunnian.Paper
