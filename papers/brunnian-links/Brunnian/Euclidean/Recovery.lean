module

public import Brunnian.Euclidean.Cyclic
public import Brunnian.Algebra.Spectrum

/-!
# Recovering the exponents without any peripheral information

Only the singular group and the set of signed pairs are compared.
The two ranks may initially differ, and no map of meridians or
components is prescribed. The converse concerns these invariants
alone. It gives no geometric realization of a homology isomorphism.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.Link
open Set Function Multiplicative Classifying Integral

variable {m n : ℕ} {L : Link 2 m} {B : Link 2 n}
    {p : Fin m → ℕ} {q : Fin n → ℕ}

def EquivalentTables (L : Link 2 m) (B : Link 2 n) : Prop :=
  ∃ h : Singular L.Complement ≃+ Singular B.Complement, ∀ v d,
    (signed v,d) ∈ L.cyclic ↔ (signed (h v),d) ∈ B.cyclic

namespace DivisorTable
variable (h : L.DivisorTable p) (j : B.DivisorTable q)
    {v : Fin m → Singular L.Complement}
    (hv : ∀ i, L.MeridianClass i (v i))

include h hv

theorem parameters :
    ∃ e : FreeH m ≃* Multiplicative (Singular L.Complement),
      (∀ i, e (axisClass i) = ofAdd (v i)) ∧
      ∀ x d, (signed (e x).toAdd,d) ∈ L.cyclic ↔ axisSpectrum p x d := by
  obtain ⟨g,a⟩ := h.basis v hv
  let f : FreeAbelianGroup (Fin m) ≃+ Singular L.Complement :=
    (FreeAbelianGroup.equivFinsupp _).trans g
  let e : FreeH m ≃* Multiplicative (Singular L.Complement) :=
    AddEquiv.toMultiplicativeRight f
  have hi (i : Fin m) : e (axisClass i) = ofAdd (v i) := by
    change ofAdd (f (FreeAbelianGroup.of i)) = _
    simp [f,FreeAbelianGroup.toFinsupp,a]
  refine ⟨e,hi,fun x d => ?_⟩
  rw [h.formula v hv]
  change (2 ≤ d ∧ ∃ i, signed (e x).toAdd = signed (v i) ∧ d ∣ p i) ↔ _
  refine and_congr Iff.rfl (exists_congr fun i => and_congr ?_ Iff.rfl)
  rw [signed_eq_iff,← hi]
  exact Signed.map_iff e

theorem at_meridian (i : Fin m) (d : ℕ) :
    (signed (v i),d) ∈ L.cyclic ↔ 2 ≤ d ∧ d ∣ p i := by
  obtain ⟨e,he,c⟩ := h.parameters hv
  have w := c (axisClass i) d
  rw [he,axisSpectrum_at_axisClass] at w
  exact w

theorem recover_label (i : Fin m) (hi : 0 < p i) :
    IsGreatest (insert 1 {d | (signed (v i),d) ∈ L.cyclic}) (p i) := by
  constructor
  · by_cases k : p i = 1
    · exact Or.inl k
    · exact Or.inr ((h.at_meridian hv i _).mpr ⟨by omega,dvd_refl _⟩)
  · rintro d (k|k)
    · exact le_trans (le_of_eq k) hi
    exact Nat.le_of_dvd hi ((h.at_meridian hv i d).mp k).2

omit hv
include j

theorem classify (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    L.EquivalentTables B ↔ ∃ σ : Fin m ≃ Fin n, ∀ i, q (σ i) = p i := by
  obtain ⟨_,v⟩ := h.exists_family
  obtain ⟨_,w⟩ := j.exists_family
  obtain ⟨a,_,ha⟩ := h.parameters v
  obtain ⟨b,_,hb⟩ := j.parameters w
  constructor
  · rintro ⟨t,ht⟩
    let f := (a.trans (AddEquiv.toMultiplicative t)).trans b.symm
    have eq : m = n := by
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (Equiv.ofFreeAbelianGroupEquiv (MulEquiv.toAdditive f))
    subst n
    refine axisSpectrum_permutation hp hq f (fun x d => ?_)
    rw [← ha,← hb,ht]
    simp only [f,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
    rfl
  · rintro ⟨σ,e⟩
    have eq : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr σ
    subst n
    obtain ⟨f,hf⟩ := (axisSpectrum_congr_iff hp hq).mpr ⟨σ,e⟩
    let t := (a.symm.trans f).trans b
    refine ⟨MulEquiv.toAdditive t,fun x d => ?_⟩
    obtain ⟨z,hz⟩ := a.surjective (ofAdd x)
    have he : x = (a z).toAdd := congrArg toAdd hz.symm
    rw [he,ha,hf,← hb]
    change _ ↔ (signed (t (a z)).toAdd,d) ∈ _
    simp only [t,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

end DivisorTable
end Brunnian.Appendix.Link
