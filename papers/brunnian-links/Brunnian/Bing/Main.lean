module

public import Brunnian.Bing.Transport
public import Brunnian.Bing.Projection
public import Brunnian.TheoremA

/-!
# Bing doubles as exotic Brunnian links

The construction is uniform in the two real parameters, the attaching
disks and the local roundings. The given-companion theorem only uses
hypothesis (1.1) for that companion. Its existence is a separate input
in the last two consequences.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

theorem word_brunnian : BrunnianWord word :=
  BrunnianWord.axis (by decide : 2 ≤ 2) (fun _ => Nat.one_pos)

/-- A particular admissible pair, used only for obtaining an
unparameterized existence assertion. -/
def Parameters.standard : Parameters where
  a := 1/2
  α := π/4
  radius := by norm_num
  angle := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩

variable {M : Four} {K : Tubed M} {P : Parameters} {D : Disks}

namespace Rounding
variable (R : Rounding P D)

/-- All conclusions of Theorem A for the explicit Bing double,
including the three distinct manifold comparisons. -/
theorem exotic (A : TheoremAInputs) (Q : PatternInputs) (h : Hypothesis11 K) :
    ∃ U L : LinkData (Fin 2), U.L = R.surface ∧ L.L = R.double K ∧
      TheoremAConclusion L U := by
  obtain ⟨U,L,S,eu,el,_⟩ := R.satellite K Q A.recognition h.1
  exact ⟨U,L,eu,el,theorem_A A S h (by simp) word_brunnian⟩

theorem brunnian (A : TheoremAInputs) (Q : PatternInputs) (h : Hypothesis11 K) :
    ExoticBrunnian (R.double K) R.surface := by
  obtain ⟨U,L,eu,el,e⟩ := R.exotic A Q h
  rw [← el,← eu]
  exact e.exotic

/-- There are product coordinates giving a positive identification
for this same companion and the same normal neighborhood. -/
theorem exotic_positive (A : TheoremAInputs) (Q : PatternInputs)
    (h : Hypothesis11 K) (signs : DiskSigns) :
    ∃ (J : Tubed M) (U L : LinkData (Fin 2)) (S : Satellite J word U L),
      J.knot = K.knot ∧ J.ext = K.ext ∧ J.tube '' cap = K.tube '' cap ∧
      U.L = R.surface ∧ L.L = R.double J ∧ S.t = Round.h ∧ S.Positive ∧
      EqOn (S.f ∘ Round.k) J.tube cap ∧ Hypothesis11 J ∧ TheoremAConclusion L U := by
  obtain ⟨J,U,L,S,ek,ee,ec,eu,el,et,ep,ef⟩ :=
    R.positive_satellite K Q A.recognition h.1 signs
  have hj : Hypothesis11 J := by rw [Hypothesis11,ee];exact h
  exact ⟨J,U,L,S,ek,ee,ec,eu,el,et,ep,ef,hj,theorem_A A S hj (by simp) word_brunnian⟩

end Rounding

/-- The rounding supports can be made arbitrarily small. The over
and under passages occur over every point of the first attaching
circle and survive the smoothing. -/
theorem bing_double (A : TheoremAInputs) (Q : PatternInputs) (T : Straightening)
    (h : Hypothesis11 K) (P : Parameters) (D : Disks)
    (W : Fin 2 → Region) (hw : ∀ i, IsOpen (W i)) (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ R : Rounding P D, (∀ i, closure (R.U i) ⊆ W i) ∧
      (∀ (s : ℝ), s^2 = 1 → ∀ p ∈ sphere 1,
        Clasp R.pattern (P.tubePoint D s p) (P.sheetPoint D s p) s) ∧
      ExoticBrunnian (R.double K) R.surface := by
  let B := A.recognition
  obtain ⟨R,hR⟩ := P.rounding_within D B.std B.shapes.capFace T W hw hj
  exact ⟨R,hR,fun _ hs _ hp => R.clasp B.shapes.capFace hs hp,R.brunnian A Q h⟩

/-- The designated companion existence input, for arbitrary permitted
radius, angle and attaching disks. -/
theorem bing_doubles_exist (A : TheoremAInputs) (Q : PatternInputs) (T : Straightening)
    (existsK : CompanionExists) (P : Parameters) (D : Disks) :
    ∃ (M : Four) (K : Tubed M) (R : Rounding P D) (U L : LinkData (Fin 2)),
      Hypothesis11 K ∧ U.L = R.surface ∧ L.L = R.double K ∧ TheoremAConclusion L U := by
  obtain ⟨M,K,h⟩ := existsK
  obtain ⟨R⟩ := P.rounding D A.recognition.std A.recognition.shapes.capFace T
  obtain ⟨U,L,eu,el,e⟩ := R.exotic A Q h
  exact ⟨M,K,R,U,L,h,eu,el,e⟩

/-- A positive satellite witness with the explicit opposite-pole
attaching disks and the parameters a = 1/2, α = π/4. -/
theorem positive_bing_double_exists (A : TheoremAInputs) (Q : PatternInputs)
    (T : Straightening) (signs : DiskSigns) (existsK : CompanionExists) :
    ∃ (M : Four) (K : Tubed M) (R : Rounding Parameters.standard Disks.standard)
        (U L : LinkData (Fin 2)) (S : Satellite K word U L),
      Hypothesis11 K ∧ U.L = R.surface ∧ L.L = R.double K ∧ S.t = Round.h ∧ S.Positive ∧
      EqOn (S.f ∘ Round.k) K.tube cap ∧ TheoremAConclusion L U := by
  obtain ⟨M,K,h⟩ := existsK
  obtain ⟨R⟩ := Parameters.standard.rounding Disks.standard A.recognition.std
    A.recognition.shapes.capFace T
  obtain ⟨J,U,L,S,_,_,_,eu,el,et,ep,ef,hj,ec⟩ := R.exotic_positive A Q h signs
  exact ⟨M,J,R,U,L,S,hj,eu,el,et,ep,ef,ec⟩

end Brunnian.Bing
