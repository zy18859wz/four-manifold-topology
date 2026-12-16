module

public import Brunnian.Satellite.Unmarked
public import Brunnian.TheoremB

/-!
# Arbitrary markings for the exact formula and Theorem B

Explicit comparison of the exterior, complement and surgery peripheral
systems lets us start with any open-axis presentation. No choice of output
framing or identification of the closed filling is implicit in the formula.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {m : ℕ} {p q : Fin m → ℕ} {M N : Four} {K : Tubed M} {J : Tubed N}
    {U D C V' : LinkData (Fin m)}

theorem ExactSpectrum.changeTarget {b : FreeGroup (Fin m) ≃* M.π}
    (hx : ExactSpectrum M b p) (a : Emb M N) (ha : IsDiff a.f M.pts N.pts) :
    ExactSpectrum N (b.trans (a.equiv (a.bijective ha))) p := by
  intro v d
  rw [← a.hOne_basis (a.bijective ha),← detects_diffeomorphism a ha]
  exact hx v d

theorem MeridianFormula.transport {u v : Fin m → V → V} (h : MeridianFormula M u p)
    (e : Peripheral M N u v) : MeridianFormula N v p := by
  obtain ⟨b,hb,hx⟩ := h.1
  exact (hx.changeTarget e.j e.diff).meridian_formula (e.basis hb)

theorem Spectra.transport (h : Spectra D p) (P : RestrictionInputs) (R : RecognitionInputs)
    (a : PeripheralComparisons D C) : Spectra C p := by
  have f := h.exterior.transport a.exterior
  exact ⟨f,h.complement.transport a.complement,h.surgery.transport a.surgery,f.interior P R⟩

/-- The signed divisor display is unchanged by arbitrary labeled pair
diffeomorphisms, even those reversing orientation. -/
theorem Spectra.pair (h : Spectra D p) (P : RestrictionInputs) (R : RecognitionInputs)
    {f : V → V} (hf : IsDiff f (sphere 4) (sphere 4)) (he : ∀ i, f '' D.L i = C.L i) :
    Spectra C p := by
  obtain ⟨a⟩ := compare_peripherals R hf he
  exact h.transport P R a

theorem theorem_4_4_presented (P : SpectrumInputs) (s : Presented K (axisWord p) U D)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (h : Hypothesis11 K) : Spectra D p := by
  obtain ⟨_,_,S,_,ec,_⟩ := s.adapt P.links.satellite.axis h.1
  obtain ⟨a⟩ := LinkData.change_coordinates P.links.recognition ec
  exact (theorem_4_4 P S hm hp h).transport P.restriction P.links.recognition a

/-- Theorem B's comparison for the open-axis presentations and arbitrary
choices of surgery data on both image links. -/
theorem theorem_B_presented (P : SpectrumInputs) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (h : Hypothesis11 K) (h' : Hypothesis11 J)
    (s : Presented K (axisWord p) U D) (t : Presented J (axisWord q) V' C)
    (hne : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i) : Different D C := by
  obtain ⟨_,_,S,_,ed,_⟩ := s.adapt P.links.satellite.axis h.1
  obtain ⟨_,_,T,_,ec,_⟩ := t.adapt P.links.satellite.axis h'.1
  exact (theorem_B_distinct P hm hp hq h h' S T hne).change_coordinates P.links.recognition ed ec

end Brunnian
