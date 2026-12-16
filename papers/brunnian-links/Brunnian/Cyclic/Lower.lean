module

public import Brunnian.CoveringLink.Replacement
public import Brunnian.Branched.Detection
public import Brunnian.Cyclic.Meridians
public import Brunnian.Cyclic.Transport

/-!
# The two inclusions in Theorem 4.4

The lower bound for the surgery manifold uses only the cyclic group
hypothesis about the companion. The upper bound comes from a compact
piece in the interior. Both comparisons keep the actual inclusion of
the common exterior, with no assumed marking of the closed manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

structure SpectrumInputs : Prop where
  links : TheoremAInputs
  branch : Branched.Inputs
  restriction : RestrictionInputs

variable {M : Four} {K : Tubed M} {m : ℕ} {p : Fin m → ℕ} {U D : LinkData (Fin m)}
    {v : FreeH m} {d : ℕ} {b : FreeGroup (Fin m) ≃* D.X.π}

namespace Satellite
variable (S : Satellite K (axisWord p) U D)
include S

theorem spectrum_lower (P : TheoremAInputs) (H : Branched.Inputs)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Nonempty (K.ext.π ≃* Zed)) (hb : MeridianBasis D.X D.u b)
    (k : Emb D.X D.Y) (he : ∀ i, EqOn (k.f ∘ D.u i) (D.v i) seam)
    (hv : axisSpectrum p v d) :
    Detects D.Y (k.hOne (b.abelianizationCongr v)) d := by
  obtain ⟨hd,i,hs,hi⟩ := hv
  let : NeZero d := ⟨by omega⟩
  have hm' : 2 ≤ Nat.card (Fin m) := by simpa using hm
  let R := P.recognition
  obtain ⟨B⟩ := branched_exists H b hb (S.branch_handle R P.avoidance hm' (.axis hm hp) i) hd
  have hu := S.lifted_unlink H R P.satellite P.avoidance h hm hp B hi
  have hy := B.detects H hb k (he i) (B.Λ.standard_fits R hu).2.2
  exact hy.congr ((hs.map b.abelianizationCongr).map k.hOne)

/-- The compact exterior is both a restriction of the closed model
and a host for the embedded companion. -/
theorem compact_exact (P : SpectrumInputs) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Hypothesis11 K) (hb : MeridianBasis D.X D.u b)
    (ha : IncludedGenerator K.ext D.X (b (axisWord p))) : ExactSpectrum D.X b p := by
  let R := P.links.recognition
  let Q := P.links.satellite
  let E := P.links.essential
  have ho := D.oriented R.link P.restriction.dimension
  have a := ha.carries (S.companion_inside Q.axis)
  obtain ⟨k,bk,he,_⟩ := D.in_surgery R.basis.surgery R.std
  intro v d
  exact ⟨spectrum_upper P.restriction E.lift.cut K.compact (h.boundary E.lift.cut)
    (h.obstruction E) ho hm hp b a,
    fun hv => restrict_detects P.restriction k bk ho
      (S.spectrum_lower P.links P.branch hm hp h.2.1 hb k he hv)⟩

theorem surgery_exact (P : SpectrumInputs) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Nonempty (K.ext.π ≃* Zed)) (hb : MeridianBasis D.X D.u b)
    (hx : ExactSpectrum D.X b p) (k : Emb D.X D.Y) (bk : Bijective k.π)
    (he : ∀ i, EqOn (k.f ∘ D.u i) (D.v i) seam) :
    ExactSpectrum D.Y (b.trans (k.equiv bk)) p := by
  have ho := D.oriented P.links.recognition.link P.restriction.dimension
  intro v d
  rw [← k.hOne_basis bk]
  exact ⟨fun hd => (hx v d).mp (restrict_detects P.restriction k bk ho hd),
    S.spectrum_lower P.links P.branch hm hp h hb k he⟩

/-- The based identification used in all subsequent comparisons. -/
theorem exact_data (P : SpectrumInputs) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Hypothesis11 K) :
    ∃ c : FreeGroup (Fin m) ≃* D.X.π, MeridianBasis D.X D.u c ∧
      IncludedGenerator K.ext D.X (c (axisWord p)) ∧ ExactSpectrum D.X c p := by
  let Q := P.links.satellite
  obtain ⟨c,hc,ha⟩ := S.companion_group Q.axis Q.surgery Q.cut h.2.1
  exact ⟨c,hc,ha,S.compact_exact P hm hp h hc ha⟩

end Satellite
end Brunnian
