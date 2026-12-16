module

public import Brunnian.Paper.SectionTwo
public import Brunnian.Germs.TestDisk

/-!
# Theorem 2.4 with the local determinant test

No isotopy matching parametrized germs is assumed by the test. After
transporting the centers in the pair, the transition preserves the
normal and tangential orientations at the center. This is equivalent to
the ball condition used in the connected-sum proof.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open KnotUnits Germs Library

variable {X Y Z : Four}

theorem oriented_sum_iff (s : SupportedMarkedIsotopyExtension)
    (cx : X.Closed) (cy : Y.Closed) (K : Tubed X) (L : Tubed Y)
    (D : SumDiagram X.pts Y.pts Z.pts) :
    OrientedSum K L D ↔ SignedBall 1 K D.leftBall ∧ SignedBall (-1) L D.rightBall :=
  ⟨fun h => ⟨signed_of_oriented h.first,signed_of_oriented h.second⟩,
    fun h => ⟨h.1.oriented s cx (by norm_num) (Partner.emb_target D.first inside_subset),
      h.2.oriented s cy (by norm_num) (Partner.emb_target D.second inside_subset)⟩⟩

/-- On a specified pair of tubes, for a specified sum, compare the
motion convention with the signs detected by three local tests. The
ambient orientation and common test disk can be chosen arbitrarily. -/
theorem sum_signs_iff (d : Disks.Parametrized) (s : SupportedMarkedIsotopyExtension)
    (cx : X.Closed) (K L : Tubed X) (D : SumDiagram X.pts X.pts Z.pts)
    (Ω : Orientation X.pts) {c : V → V} (hc : IsEmb c (disk 4) cap) :
    SameSense K L ∧ OrientedSum K L D ↔
    0 < diskVolume Ω (K.tube ∘ c) * diskVolume Ω (L.tube ∘ c) ∧
    DirectBall 1 K D.leftBall ∧ DirectBall (-1) L D.rightBall := by
  have a : OrientedBall 1 K D.leftBall ↔ DirectBall 1 K D.leftBall :=
    oriented_iff_direct s cx (by norm_num) (Partner.emb_target D.first inside_subset)
  have b : OrientedBall (-1) L D.rightBall ↔ DirectBall (-1) L D.rightBall :=
    oriented_iff_direct s cx (by norm_num) (Partner.emb_target D.second inside_subset)
  rw [sameSense_iff_volume d cx Ω hc,← a,← b]
  exact and_congr_right fun _ => ⟨fun h => ⟨h.first,h.second⟩,fun h => ⟨h.1,h.2⟩⟩

namespace Paper

/-- Each puncturing chart is tested using the derivative of the
coordinate change at the center, with opposite reference hemispheres. -/
theorem theorem_2_4_by_determinant
    (u : TubularUniqueness cap belt) (p : PairGeometry)
    (K : Tubed X) (hx : X.pts = sphere 4) :
    (∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts), SameSense K L ∧
       SignedBall 1 K D.leftBall ∧ SignedBall (-1) L D.rightBall ∧
       Bounds (joined K L D) X.pts) ↔ Diffeomorphic K.complement cylinder := by
  rw [← theorem_2_4 u p K hx]
  have c := standard_round_inputs.closed hx
  unfold HasInverse
  simp only [oriented_sum_iff p.extend c c,and_assoc]

/-- Test each of the two ordinary determinants directly on the
cutting balls in tube coordinates. This statement uses no ambient
motion in either the orientation tests or the normalization of the
two ambient orientations. -/
theorem theorem_2_4_coordinates
    (u : TubularUniqueness cap belt) (p : PairGeometry)
    (K : Tubed X) (hx : X.pts = sphere 4) :
    (∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts), Aligned K L ∧
       DirectBall 1 K D.leftBall ∧ DirectBall (-1) L D.rightBall ∧
       Bounds (joined K L D) X.pts) ↔ Diffeomorphic K.complement cylinder := by
  let t := p.units u
  have c := standard_round_inputs.closed hx
  constructor
  · rintro ⟨L,D,h,a,b,e⟩
    exact (theorem_2_4 u p K hx).mp ⟨L,D,h.sense,
      ⟨a.oriented p.extend c (by norm_num) (Partner.emb_target D.first inside_subset),
       b.oriented p.extend c (by norm_num) (Partner.emb_target D.second inside_subset)⟩,e⟩
  · intro h
    obtain ⟨L,D,m,a,b,e⟩ :=
      fixed_inverse_of_standard t.geometry t.regroup.partner t.regroup.extension t.disks K hx h
    exact ⟨L,D,m,direct_of_fixed (by norm_num) a,direct_of_fixed (by norm_num) b,e⟩

/-- With the usual transport of ambient orientation between the two
tube charts, every choice of sign-correct cutting balls is allowed. -/
theorem theorem_2_4_direct
    (u : TubularUniqueness cap belt) (p : PairGeometry)
    (K : Tubed X) (hx : X.pts = sphere 4) :
    (∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts), SameSense K L ∧
       DirectBall 1 K D.leftBall ∧ DirectBall (-1) L D.rightBall ∧
       Bounds (joined K L D) X.pts) ↔ Diffeomorphic K.complement cylinder := by
  have c := standard_round_inputs.closed hx
  constructor
  · rintro ⟨L,D,h,a,b,e⟩
    exact (theorem_2_4 u p K hx).mp ⟨L,D,h,
      ⟨a.oriented p.extend c (by norm_num) (Partner.emb_target D.first inside_subset),
       b.oriented p.extend c (by norm_num) (Partner.emb_target D.second inside_subset)⟩,e⟩
  · intro h
    obtain ⟨L,D,m,e⟩ := (theorem_2_4_coordinates u p K hx).mpr h
    exact ⟨L,D,m.sense,e⟩

/-- The inverse criterion purely in terms of smooth charts, orientations,
determinants and a spanning ball. No restriction on the positions of the
summands or the centers of the punctures is used. -/
theorem theorem_2_4_volume
    (u : TubularUniqueness cap belt) (p : PairGeometry)
    (K : Tubed X) (hx : X.pts = sphere 4) (Ω : Orientation X.pts)
    {c : V → V} (hc : IsEmb c (disk 4) cap) :
    (∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts),
       0 < diskVolume Ω (K.tube ∘ c) * diskVolume Ω (L.tube ∘ c) ∧
       DirectBall 1 K D.leftBall ∧ DirectBall (-1) L D.rightBall ∧
       Bounds (joined K L D) X.pts) ↔ Diffeomorphic K.complement cylinder := by
  rw [← theorem_2_4_direct u p K hx]
  simp only [sameSense_iff_volume p.disks (standard_round_inputs.closed hx) Ω hc]

/-- A fixed test disk and the intrinsic comparison of its two ambient
orientations suffice, even when an ambient orientation was not supplied. -/
theorem theorem_2_4_signs
    (u : TubularUniqueness cap belt) (p : PairGeometry)
    (K : Tubed X) (hx : X.pts = sphere 4) :
    (∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts),
       Disks.SameSign 4 X.pts (K.tube ∘ patch 1) (L.tube ∘ patch 1) ∧
       DirectBall 1 K D.leftBall ∧ DirectBall (-1) L D.rightBall ∧
       Bounds (joined K L D) X.pts) ↔ Diffeomorphic K.complement cylinder := by
  rw [← theorem_2_4_direct u p K hx]
  simp only [sameSense_iff_sign_any p.disks hx (patch_embedding (s := 1) (by norm_num))]

end Paper
end Brunnian
