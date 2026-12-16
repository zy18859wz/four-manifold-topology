module

public import Brunnian.Cyclic.Main

/-!
# Unmarked comparison of the cyclic surgery spectra

A closed surgery manifold is tested on its compact exterior. This permits
the proof to use only orientability of the exterior. The test is justified
by the two *proved* exact spectra and their compatible markings. For
exteriors, open complements and manifolds with boundary the identity
embedding serves the same purpose.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

variable {M N X : Four} {m n d : ℕ} {p q : Fin m → ℕ} {b : FreeGroup (Fin m) ≃* X.π}

structure SpectrumWitness (M : Four) (p : Fin m → ℕ) where
  source : Four
  basis : FreeGroup (Fin m) ≃* source.π
  j : Emb source M
  iso : Bijective j.π
  orient : Orientable source.pts
  small : ExactSpectrum source basis p
  full : ExactSpectrum M (basis.trans (j.equiv iso)) p

theorem ExactSpectrum.witness (h : ExactSpectrum X b p) (ho : Orientable X.pts) :
    Nonempty (SpectrumWitness X p) := by
  have bi : Bijective (Emb.id X).π := bijective_id
  have he : b.trans ((Emb.id X).equiv bi) = b := MulEquiv.ext (fun _ => rfl)
  exact ⟨X,b,Emb.id X,bi,ho,h,by rw [he]; exact h⟩

namespace SpectrumWitness
variable (W : SpectrumWitness M p)

def marking : FreeGroup (Fin m) ≃* M.π := W.basis.trans (W.j.equiv W.iso)

theorem detects (v : FreeH m) (d : ℕ) :
    Detects M (W.marking.abelianizationCongr v) d ↔ axisSpectrum p v d :=
  W.full v d

include W in
theorem restricts (P : RestrictionInputs) (a : Emb M N) (ha : Bijective a.π)
    {v : HOne M} (h : Detects N (a.hOne v) d) : Detects M v d := by
  obtain ⟨v,rfl⟩ := W.marking.abelianizationCongr.surjective v
  apply (W.detects v d).mpr
  apply (W.small v d).mp
  apply restrict_detects P (a.comp W.j) (ha.comp W.iso) W.orient
  rw [Emb.hOne_comp,W.j.hOne_basis W.iso]
  exact h

include W in
theorem rank {q : Fin n → ℕ} (V : SpectrumWitness N q)
    (a : Emb M N) (ha : Bijective a.π) : m = n := by
  let e := (W.marking.trans (a.equiv ha)).trans V.marking.symm
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofFreeGroupEquiv e)

variable (V : SpectrumWitness N q)

/-- The actual homology transformation in the two systems of coordinates. -/
def coordinateMap (a : Emb M N) (ha : Bijective a.π) : MulAut (FreeH m) :=
  (W.marking.abelianizationCongr.trans (a.equiv ha).abelianizationCongr).trans
    V.marking.abelianizationCongr.symm

theorem coordinate_apply (a : Emb M N) (ha : Bijective a.π) (v : FreeH m) :
    V.marking.abelianizationCongr (W.coordinateMap V a ha v) =
      a.hOne (W.marking.abelianizationCongr v) := by
  rw [coordinateMap,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  rfl

theorem inclusion (P : RestrictionInputs) (a : Emb M N) (ha : Bijective a.π)
    (v : FreeH m) (d : ℕ) :
    axisSpectrum q (W.coordinateMap V a ha v) d → axisSpectrum p v d := by
  rw [← W.detects,← V.detects,W.coordinate_apply]
  exact W.restricts P a ha

theorem equality (a : Emb M N) (ha : IsDiff a.f M.pts N.pts)
    (v : FreeH m) (d : ℕ) :
    axisSpectrum p v d ↔ axisSpectrum q (W.coordinateMap V a (a.bijective ha) v) d := by
  rw [← W.detects,← V.detects,W.coordinate_apply]
  exact detects_diffeomorphism a ha _ _

/-- A diffeomorphism identifies visible axes up to sign, including their
multiplicities. Entries equal to one are matched using the rank. -/
theorem recover_signed (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (a : Emb M N) (ha : IsDiff a.f M.pts N.pts) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, q (σ i) = p i) ∧ ∀ i, 2 ≤ p i →
      Signed (a.hOne (homologyBasis W.marking i)) (homologyBasis V.marking (σ i)) := by
  obtain ⟨σ,hσ,h⟩ := axisSpectrum_permutation_signed hp hq _ (W.equality V a ha)
  refine ⟨σ,hσ,fun i hi => ?_⟩
  have hs := (h i hi).map V.marking.abelianizationCongr
  rw [W.coordinate_apply] at hs
  exact hs

include W V in
theorem recover (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : Diffeomorphic M.pts N.pts) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i := by
  obtain ⟨a,ha,_⟩ := Emb.of_diffeomorphic M N h
  exact axisSpectrum_permutation hp hq _ (W.equality V a ha)

include W V in
theorem distinct (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i) :
    ¬ Diffeomorphic M.pts N.pts :=
  fun e => h (W.recover V hp hq e)

theorem prime {r s : ℕ} (W : SpectrumWitness M (fun _ : Fin m => r))
    (V : SpectrumWitness N (fun _ : Fin m => s)) (P : RestrictionInputs) (hm : 2 ≤ m)
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (a : Emb M N) : ¬ Bijective a.π := by
  intro ha
  apply axisSpectrum_prime_noninclusion hm hs hr hne.symm (W.coordinateMap V a ha).symm
  intro v d h
  apply W.inclusion V P a ha
  rwa [MulEquiv.apply_symm_apply]

end SpectrumWitness
end Brunnian
