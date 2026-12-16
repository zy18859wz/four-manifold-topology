module

public import Brunnian.Appendix.Main
public import Brunnian.Appendix.SmoothMeridian

/-!
# Proposition A.1 with the smooth meridional criterion

The external boundary-link theorem may be supplied for ordinary smooth
meridians. All comparisons involving homeomorphisms, choice of centers,
basing paths and changes of orientation take place inside the proof.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function

namespace Link

/-- Surjectivity with prescribed values on based smooth normal circles. -/
def HasSmoothMeridionalEpi {n m : ℕ} (L : Link n m) : Prop :=
  ∃ (b : L.Complement) (χ : FundamentalGroup L.Complement b →* FreeGroup (Fin m)),
    Surjective χ ∧ ∀ i, ∃ μ, L.SmoothMeridian b i μ ∧ χ μ = FreeGroup.of i

theorem smoothEpi_iff {n m : ℕ} (L : Link n m) (hn : 1 ≤ n) :
    L.HasSmoothMeridionalEpi ↔ L.HasMeridionalEpi := by
  simp only [HasSmoothMeridionalEpi,HasMeridionalEpi,smoothMeridian_iff hn]

/-- Even the transverse coordinates may be fixed before choosing the
epimorphism. Every path still ends at the foot of the chosen circle. -/
theorem prescribed_iff {n m : ℕ} (L : Link n m) (hn : 1 ≤ n)
    (A : Fin m → PairChart L) (c : ∀ i, (A i).a 0 ∈ L.component i) :
    L.HasSmoothMeridionalEpi ↔
      ∃ (b : L.Complement) (χ : FundamentalGroup L.Complement b →* FreeGroup (Fin m)),
        Surjective χ ∧ ∀ i, ∃ μ, (A i).Turns b μ ∧ χ μ = FreeGroup.of i := by
  have e (b : L.Complement) (i : Fin m) (μ : FundamentalGroup L.Complement b) :
      L.SmoothMeridian b i μ ↔ (A i).Turns b μ :=
    (smoothMeridian_iff hn).trans (meridian_iff_turns hn _ (c i))
  simp only [HasSmoothMeridionalEpi,e]

end Link

/-- Smythe–Gutiérrez in the smooth category, as in Sato, Lemma 1.1,
and Hillman, Theorem 1.5. -/
def SmoothSmytheGutierrez : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ L : Link n m, L.IsBoundaryLink ↔ L.HasSmoothMeridionalEpi

theorem smoothSmytheGutierrez_iff : SmoothSmytheGutierrez ↔ SmytheGutierrez :=
  ⟨fun h {_ _} hn hm L => (h hn hm L).trans (L.smoothEpi_iff hn),
   fun h {_ _} hn hm L => (h hn hm L).trans (L.smoothEpi_iff hn).symm⟩

theorem proposition_A_1_smooth (sg : SmoothSmytheGutierrez) (kom : Komatsu)
    (disks : FiniteDiskTheorem) {n m : ℕ} {L U : Link n m} (hn : 1 ≤ n)
    (hne : n ≠ 2) (hU : U.IsUnlink) (ht : L.TopologicallyIsotopic U) :
    L.SmoothlyIsotopic U :=
  proposition_A_1 (smoothSmytheGutierrez_iff.mp sg) kom disks hn hne hU ht

end Brunnian.Appendix
