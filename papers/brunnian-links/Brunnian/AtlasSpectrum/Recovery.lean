module

public import Brunnian.AtlasSpectrum.Tables
public import Brunnian.Algebra.Spectrum

/-!
# Recovering exponents and visible singular classes

The rank counts all coordinates. Each marked class has its precise
degree set, including the empty one at exponent one. An unmarked
comparison determines a matching of exponents, with a prescribed
image on every visible signed coordinate.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function Integral Multiplicative

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {m n : ℕ}
    {μ : Fin m → Singular E → Prop} {ν : Fin n → Singular F → Prop}
    {p : Fin m → ℕ} {q : Fin n → ℕ}

def EquivalentTables (A : Atlas 4 E) (B : Atlas 4 F) : Prop :=
  ∃ g : Singular E ≃+ Singular F, ∀ v d,
    (signed v,d) ∈ A.cyclic ↔ (signed (g v),d) ∈ B.cyclic

namespace Table
variable (h : A.Table μ p) (k : B.Table ν q)
include h

theorem generators : ∃ v : Fin m → Singular E, ∀ i, μ i (v i) := by
  obtain ⟨a,ha,_⟩ := h
  exact ⟨fun i => (a (axisClass i)).toAdd,ha⟩

/-- Every independent choice of signs gives an integral basis. -/
theorem basis (v : Fin m → Singular E) (hv : ∀ i, μ i (v i)) :
    ∃ b : (Fin m →₀ ℤ) ≃+ Singular E, ∀ i, b (Finsupp.single i 1) = v i := by
  obtain ⟨a,_,hs,_⟩ := h
  have he (i : Fin m) : Signed (a.symm (ofAdd (v i))) (axisClass i) := by
    simpa only [a.symm_apply_apply] using (hs i _ (hv i)).map a.symm
  obtain ⟨b,hb⟩ := Signed.change_generators (MulEquiv.refl (FreeGroup (Fin m)))
    (fun i => a.symm (ofAdd (v i))) he
  let e : FreeAbelianGroup (Fin m) ≃+ Singular E := MulEquiv.toAdditiveLeft (b.trans a)
  let f := FreeAbelianGroup.equivFinsupp (Fin m)
  refine ⟨f.symm.trans e,fun i => ?_⟩
  have fi : f (FreeAbelianGroup.of i) = Finsupp.single i 1 := by
    simp [f,FreeAbelianGroup.toFinsupp]
  rw [AddEquiv.trans_apply,← fi,f.symm_apply_apply]
  exact congrArg toAdd ((congrArg a (hb i)).trans (a.apply_symm_apply _))

theorem signed_iff {i j : Fin m} {v w : Singular E} (hv : μ i v) (hw : μ j w) :
    signed v = signed w ↔ i = j := by
  obtain ⟨a,_,hs,_⟩ := h
  rw [signed_eq_iff]
  refine ⟨fun e => ?_,?_⟩
  · exact signed_axisClass_iff.mp ((Signed.map_iff a).mp
      ((hs i v hv).symm.trans (e.trans (hs j w hw))))
  · rintro rfl
    exact (hs i v hv).trans (hs i w hw).symm

theorem at_class {i : Fin m} {v : Singular E} (hv : μ i v) (d : ℕ) :
    (signed v,d) ∈ A.cyclic ↔ 2 ≤ d ∧ d ∣ p i := by
  obtain ⟨a,_,hs,ha⟩ := h
  have e : signed v = signed (a (axisClass i)).toAdd := signed_eq_iff.mpr (hs i _ hv)
  rw [e,ha,axisSpectrum_at_axisClass]

theorem greatest {i : Fin m} {v : Singular E} (hv : μ i v) (hp : 0 < p i) :
    IsGreatest (insert 1 {d | (signed v,d) ∈ A.cyclic}) (p i) := by
  constructor
  · by_cases e : p i = 1
    · exact Or.inl e
    exact Or.inr ((h.at_class hv _).mpr ⟨by omega,dvd_refl _⟩)
  · rintro d (hd|hd)
    · exact hd.le.trans hp
    exact Nat.le_of_dvd hp ((h.at_class hv d).mp hd).2

theorem invisible {i : Fin m} {v : Singular E} (hv : μ i v) (hp : 0 < p i) :
    (¬∃ d, (signed v,d) ∈ A.cyclic) ↔ p i = 1 := by
  rw [← axisSpectrum_unseen_iff i hp]
  exact not_congr (exists_congr fun d =>
    (h.at_class hv d).trans (axisSpectrum_at_axisClass i).symm)

include k

theorem rank (g : Singular E ≃+ Singular F) : m = n := by
  obtain ⟨a,_⟩ := h
  obtain ⟨b,_⟩ := k
  let e := (a.trans (AddEquiv.toMultiplicative g)).trans b.symm
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (Equiv.ofFreeAbelianGroupEquiv (MulEquiv.toAdditive e))

theorem recover_signed (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (g : Singular E ≃+ Singular F)
    (hg : ∀ v d, (signed v,d) ∈ A.cyclic ↔ (signed (g v),d) ∈ B.cyclic) :
    ∃ σ : Fin m ≃ Fin n, (∀ i, q (σ i) = p i) ∧
      ∀ i, 2 ≤ p i → ∀ v w, μ i v → ν (σ i) w → signed (g v) = signed w := by
  obtain rfl := h.rank k g
  obtain ⟨a,_,sa,ha⟩ := h
  obtain ⟨b,_,sb,hb⟩ := k
  let t := AddEquiv.toMultiplicative g
  let e := (a.trans t).trans b.symm
  have comm (v : FreeH m) : b (e v) = t (a v) := b.apply_symm_apply _
  have eq (v : FreeH m) (d : ℕ) : axisSpectrum p v d ↔ axisSpectrum q (e v) d := by
    rw [← ha,← hb,comm]
    exact hg _ _
  obtain ⟨σ,hσ,hs⟩ := axisSpectrum_permutation_signed hp hq e eq
  refine ⟨σ,hσ,fun i hi v w hv hw => signed_eq_iff.mpr ?_⟩
  have he := (hs i hi).map b
  rw [comm] at he
  exact ((sa i v hv).map t).trans (he.trans (sb _ w hw).symm)

theorem classify (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    A.EquivalentTables B ↔ ∃ σ : Fin m ≃ Fin n, ∀ i, q (σ i) = p i := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨σ,hσ,_⟩ := h.recover_signed k hp hq g hg
    exact ⟨σ,hσ⟩
  · rintro ⟨σ,hσ⟩
    have eq : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr σ
    subst n
    obtain ⟨a,_,_,ha⟩ := h
    obtain ⟨b,_,_,hb⟩ := k
    obtain ⟨e,he⟩ := (axisSpectrum_congr_iff hp hq).mpr ⟨σ,hσ⟩
    let g := (a.symm.trans e).trans b
    refine ⟨MulEquiv.toAdditive g,fun v d => ?_⟩
    obtain ⟨x,hx⟩ := a.surjective (ofAdd v)
    have hv : v = (a x).toAdd := congrArg toAdd hx.symm
    rw [hv,ha,he,← hb]
    change _ ↔ (signed (g (a x)).toAdd,d) ∈ B.cyclic
    simp only [g,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

end Table
end Brunnian.Classifying.Atlas
