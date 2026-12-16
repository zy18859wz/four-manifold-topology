module

public import Brunnian.Cyclic.OpenEmbeddings

/-!
# Comparing exponent tuples by embeddings in both directions

Any of the four models of the first link may embed in any of the four
models of the second, and different models may be used for the return
embedding. When both maps induce isomorphisms, the tuple is determined
up to permutation. This includes the exponents equal to one.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CyclicEmbeddings
open Set Function

variable {m : ℕ} {p q r : Fin m → ℕ} {M N : Four} {D C : LinkData (Fin m)}

theorem CanDivide.refl (p : Fin m → ℕ) : CanDivide p p :=
  ⟨Equiv.refl _,fun _ => dvd_refl _⟩

theorem CanDivide.trans (a : CanDivide p q) (b : CanDivide q r) : CanDivide p r := by
  obtain ⟨s,f⟩ := a
  obtain ⟨t,g⟩ := b
  exact ⟨t.trans s,fun i => dvd_trans (g i) (f (t i))⟩

theorem CanDivide.sum_le (a : CanDivide p q) (hp : ∀ i, 0 < p i) :
    ∑ i, q i ≤ ∑ i, p i := by
  obtain ⟨s,f⟩ := a
  exact (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Nat.le_of_dvd (hp (s i)) (f i))).trans_eq (Equiv.sum_comp s p)

theorem CanDivide.antisymm (a : CanDivide p q) (b : CanDivide q p)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ s : Equiv.Perm (Fin m), ∀ i, q (s i) = p i := by
  obtain ⟨s,f⟩ := a
  have eq (i : Fin m) : q i = p (s i) := by
    by_contra hn
    have t : ∑ i, q i < ∑ i, p (s i) := Finset.sum_lt_sum
      (fun j _ => Nat.le_of_dvd (hp _) (f j))
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (Nat.le_of_dvd (hp _) (f i)) hn⟩
    exact (not_lt_of_ge (b.sum_le hq)) (t.trans_eq (Equiv.sum_comp s p))
  exact ⟨s.symm,fun i => (eq _).trans (congrArg p (s.apply_symm_apply i))⟩

/-- The compact exterior, open complement, surgery manifold and actual
interior, up to unmarked diffeomorphism. -/
def Associated (D : LinkData (Fin m)) (M : Four) : Prop :=
  Diffeomorphic M.pts D.X.pts ∨ Diffeomorphic M.pts D.O.pts ∨
    Diffeomorphic M.pts D.Y.pts ∨ Diffeomorphic M.pts (int4 D.X.pts)

theorem Associated.witness (u : Associated D M) (P : SpectrumInputs) (x : Spectra D p) :
    ∃ A : Four, Diffeomorphic M.pts A.pts ∧ Nonempty (SpectrumWitness A p) := by
  have a := spectra_witness P x
  rcases u with e|e|e|e
  · exact ⟨_,e,a.exterior⟩
  · exact ⟨_,e,a.complement⟩
  · exact ⟨_,e,a.surgery⟩
  · obtain ⟨I,h,w⟩ := interior_nonempty P x
    exact ⟨I,by rw [h]; exact e,w⟩

def EmbedsModel (D C : LinkData (Fin m)) : Prop :=
  ∃ M N : Four, Associated D M ∧ Associated C N ∧ ∃ f : Emb M N, Bijective f.π

theorem EmbedsModel.divisibility (a : EmbedsModel D C) (P : SpectrumInputs)
    (x : Spectra D p) (y : Spectra C q) (hq : ∀ i, 0 < q i) : CanDivide p q := by
  obtain ⟨M,N,u,v,f,hf⟩ := a
  obtain ⟨A,hA,s⟩ := u.witness P x
  obtain ⟨B,hB,t⟩ := v.witness P y
  obtain ⟨i,_,hi⟩ := Emb.of_diffeomorphic A M hA.symm
  obtain ⟨j,_,hj⟩ := Emb.of_diffeomorphic N B hB
  exact divides P.restriction s t hq (j.comp (f.comp i)) (hj.comp (hf.comp hi))

theorem permutation_of_mutual (P : SpectrumInputs)
    (x : Spectra D p) (y : Spectra C q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (a : EmbedsModel D C) (b : EmbedsModel C D) :
    ∃ s : Equiv.Perm (Fin m), ∀ i, q (s i) = p i :=
  (a.divisibility P x y hq).antisymm (b.divisibility P y x hp) hp hq

/-- If the tuple is different, even mutual embeddings between possibly
different models are obstructed in at least one direction. -/
theorem one_direction_excluded (P : SpectrumInputs)
    (x : Spectra D p) (y : Spectra C q) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hne : ¬ ∃ s : Equiv.Perm (Fin m), ∀ i, q (s i) = p i) :
    (¬ EmbedsModel D C) ∨ ¬ EmbedsModel C D :=
  Classical.or_iff_not_imp_left.mpr fun a b =>
    hne (permutation_of_mutual P x y hp hq (not_not.mp a) b)

/-- An obstruction for all positive ranks in the constant-prime case.
For distinct primes, no such embedding exists. No preservation of a particular choice of meridians is required. -/
theorem prime_excluded {r s : ℕ} (hm : 0 < m) (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (P : SpectrumInputs) (x : Spectra D (fun _ => r)) (y : Spectra C (fun _ => s)) :
    ¬ EmbedsModel D C := by
  intro v
  obtain ⟨σ,d⟩ := v.divisibility P x y (fun _ => hs.pos)
  exact hne ((Nat.prime_dvd_prime_iff_eq hs hr).mp (d ⟨0,hm⟩)).symm

end Brunnian.CyclicEmbeddings
