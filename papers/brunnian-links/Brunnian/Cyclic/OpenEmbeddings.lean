module

public import Brunnian.Cyclic.Markings
public import Brunnian.Cyclic.Saturation

/-!
# Restrictions on embeddings between interiors

Every target axis with exponent at least two has a distinct source
axis over it. The target exponent divides the corresponding source
exponent. This applies to the actual interiors with any choice of
basepoint and to satellites presented using open axes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CyclicEmbeddings
open Function Set CoverGroups KnotUnits

variable {M N I I' : Four} {m d : ℕ} {p q : Fin m → ℕ}
    {D U C U' : LinkData (Fin m)} {K : Tubed M} {J : Tubed N}

theorem concrete_j (P : MorseInputs) {s : ℕ} (h : IsJ s M) (k : IsJ s N) :
    Diffeomorphic M.pts N.pts := by
  obtain ⟨oa,F,hf⟩ := Morse.of_j P h
  obtain ⟨ob,G,hg⟩ := Morse.of_j P k
  have hG : G.Counts 1 (1+s-1) (1+s-1) 1 := by
    rw [Nat.add_comm 1 s, Nat.add_sub_cancel]
    exact hg
  exact (Morse.compare P.toCutInputs h.1 oa k.1 ob hf hG (by decide)).2

theorem all_j_targets (P : MorseInputs) (A : Four) :
    FitsJ A ↔ ∃ s : ℕ, ∀ B : Four, IsJ s B → ∃ j : Emb A B, Injective j.π := by
  constructor
  · rintro ⟨s,B,hB,j,hj⟩
    refine ⟨s,fun C hC => ?_⟩
    obtain ⟨k,_,hk⟩ := Emb.of_diffeomorphic B C (concrete_j P hB hC)
    exact ⟨k.comp j,hk.1.comp hj⟩
  · rintro ⟨s,h⟩
    obtain ⟨B,hB⟩ := Morse.exists_j P s
    exact ⟨s,B,hB,h B hB⟩

theorem interior_witness (P : SpectrumInputs) (h : Spectra D p)
    (hi : I.pts = int4 D.X.pts) : Nonempty (SpectrumWitness I p) := by
  obtain ⟨j,_,_,⟨b,hb,_⟩,_⟩ := h.interior hi
  exact hb.witness (P.restriction.dimension.orient j
    (D.oriented P.links.recognition.link P.restriction.dimension))

theorem interior_nonempty (P : SpectrumInputs) (h : Spectra D p) :
    ∃ I : Four, I.pts = int4 D.X.pts ∧ Nonempty (SpectrumWitness I p) := by
  obtain ⟨I,_,_,hi,_⟩ := P.links.recognition.product.collar D.X
  exact ⟨I,hi,interior_witness P h hi⟩

theorem prime_interiors (P : SpectrumInputs) (hm : 2 ≤ m) {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (h : Hypothesis11 K)
    (h' : Hypothesis11 J) (S : Presented K (axisWord (fun _ => r)) U D)
    (T : Presented J (axisWord (fun _ => s)) U' C)
    (hi : I.pts = int4 D.X.pts) (hj : I'.pts = int4 C.X.pts) :
    Incomparable I I' := by
  have hx := theorem_4_4_presented P S hm (fun _ => hr.pos) h
  have hy := theorem_4_4_presented P T hm (fun _ => hs.pos) h'
  exact SpectrumWitness.incomparable (interior_witness P hx hi)
    (interior_witness P hy hj) P.restriction hm hr hs hne

/-- Every visible target axis comes from a distinct signed source axis. -/
theorem embedding_divisors (P : RestrictionInputs) (W : SpectrumWitness M p)
    (V : SpectrumWitness N q) (a : Emb M N) (ha : Bijective a.π) :
    ∃ f : {i // 2 ≤ q i} → Fin m, Injective f ∧
      ∀ i, q i.val ∣ p (f i) ∧
        Signed (a.hOne (homologyBasis W.marking (f i))) (homologyBasis V.marking i.val) := by
  let e := W.coordinateMap V a ha
  have h (i : {i // 2 ≤ q i}) :
      ∃ j : Fin m, Signed (e.symm (axisClass i.val)) (axisClass j) ∧ q i.val ∣ p j := by
    have hq : axisSpectrum q (e (e.symm (axisClass i.val))) (q i.val) := by
      rw [e.apply_symm_apply]
      exact ⟨i.property,i.val,Signed.refl _,dvd_refl _⟩
    exact (W.inclusion V P a ha _ _ hq).2
  choose f hf hd using h
  refine ⟨f,?_,fun i => ⟨hd i,?_⟩⟩
  · intro i j he
    apply Subtype.ext
    apply signed_axisClass_iff.mp
    apply (Signed.map_iff e.symm).mp
    exact (hf i).trans ((signed_axisClass_iff.mpr he).trans (hf j).symm)
  · have hs := (hf i).symm.map e
    rw [e.apply_symm_apply] at hs
    have hw := hs.map V.marking.abelianizationCongr
    change Signed (V.marking.abelianizationCongr (W.coordinateMap V a ha (axisClass (f i)))) _ at hw
    rw [W.coordinate_apply] at hw
    exact hw

theorem interior_divisors (P : SpectrumInputs) (x : Spectra D p) (y : Spectra C q)
    (hi : I.pts = int4 D.X.pts) (hj : I'.pts = int4 C.X.pts)
    (a : Emb I I') (ha : Bijective a.π) :
    ∃ f : {i // 2 ≤ q i} → Fin m, Injective f ∧ ∀ i, q i.val ∣ p (f i) := by
  obtain ⟨W⟩ := interior_witness P x hi
  obtain ⟨V⟩ := interior_witness P y hj
  obtain ⟨f,hf,h⟩ := embedding_divisors P.restriction W V a ha
  exact ⟨f,hf,fun i => (h i).1⟩

theorem any_meridian_basis {u : Fin m → V → V} {b : FreeGroup (Fin m) ≃* M.π}
    (hx : MeridianFormula M u p) (hb : MeridianBasis M u b) : ExactSpectrum M b p := by
  intro x d
  rw [← mem_cyclicSurgery, hx.2 (fun i => b (FreeGroup.of i)) hb]
  change (2 ≤ d ∧ ∃ i, signedClass (b.abelianizationCongr x) =
    signedClass (homologyBasis b i) ∧ d ∣ p i) ↔ _
  exact and_congr_right fun _ => exists_congr fun i => and_congr_left fun _ =>
    signedClass_eq_iff.trans (Signed.map_iff (x := x) (y := axisClass i) b.abelianizationCongr)

theorem spectra_witness (P : SpectrumInputs) (hx : Spectra D p) : LinkSpectra D p := by
  let R := P.links.recognition
  obtain ⟨b,hb,x⟩ := hx.exterior.1
  obtain ⟨c,_,o⟩ := hx.complement.1
  obtain ⟨k,bk,e,_⟩ := D.in_surgery R.basis.surgery R.std
  have ho := D.oriented R.link P.restriction.dimension
  exact ⟨x.witness ho,o.witness (D.open_oriented R.link P.restriction.dimension),
    ⟨D.X,b,k,bk,ho,x,any_meridian_basis hx.surgery (hb.along k bk e)⟩⟩

theorem prime_presented (P : SpectrumInputs) (hm : 2 ≤ m) {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (h : Hypothesis11 K)
    (h' : Hypothesis11 J) (S : Presented K (axisWord (fun _ => r)) U D)
    (T : Presented J (axisWord (fun _ => s)) U' C) :
    Incomparable D.X C.X ∧ Incomparable D.O C.O ∧ Incomparable D.Y C.Y := by
  have a := spectra_witness P (theorem_4_4_presented P S hm (fun _ => hr.pos) h)
  have b := spectra_witness P (theorem_4_4_presented P T hm (fun _ => hs.pos) h')
  exact ⟨SpectrumWitness.incomparable a.exterior b.exterior P.restriction hm hr hs hne,
    SpectrumWitness.incomparable a.complement b.complement P.restriction hm hr hs hne,
    SpectrumWitness.incomparable a.surgery b.surgery P.restriction hm hr hs hne⟩

/-- A one-way embedding imposes divisibility after a permutation.
An exponent of one imposes no condition. -/
theorem permutation_dvd (P : RestrictionInputs) (W : SpectrumWitness M p)
    (V : SpectrumWitness N q) (hq : ∀ i, 0 < q i)
    (a : Emb M N) (ha : Bijective a.π) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, q i ∣ p (σ i)) ∧
      ∀ i, 2 ≤ q i →
        Signed (a.hOne (homologyBasis W.marking (σ i))) (homologyBasis V.marking i) := by
  classical
  obtain ⟨f,hf,h⟩ := embedding_divisors P W V a ha
  let e : {i // 2 ≤ q i} ≃ {j // j ∈ range f} := Equiv.ofInjective f hf
  refine ⟨e.extendSubtype,fun i => ?_,fun i hi => ?_⟩
  · by_cases hi : 2 ≤ q i
    · rw [Equiv.extendSubtype_apply_of_mem e i hi]
      exact (h ⟨i,hi⟩).1
    · have := hq i
      rw [show q i = 1 by omega]
      exact one_dvd _
  · rw [Equiv.extendSubtype_apply_of_mem e i hi]
    exact (h ⟨i,hi⟩).2

/-- A necessary condition on every embedding of members of the
exponent family inducing an isomorphism on fundamental groups. -/
def CanDivide (p q : Fin m → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i, q i ∣ p (σ i)

theorem divides (P : RestrictionInputs) (W : Nonempty (SpectrumWitness M p))
    (V : Nonempty (SpectrumWitness N q)) (hq : ∀ i, 0 < q i)
    (a : Emb M N) (ha : Bijective a.π) : CanDivide p q := by
  obtain ⟨σ,d,_⟩ := permutation_dvd P W.some V.some hq a ha
  exact ⟨σ,d⟩

theorem divides_of_embedding (P : SpectrumInputs) (x : Spectra D p)
    (y : Spectra C q) (hq : ∀ i, 0 < q i) :
    (∀ a : Emb D.X C.X, Bijective a.π → CanDivide p q) ∧
    (∀ a : Emb D.O C.O, Bijective a.π → CanDivide p q) ∧
    (∀ a : Emb D.Y C.Y, Bijective a.π → CanDivide p q) ∧
    (∀ I I' : Four, I.pts = int4 D.X.pts → I'.pts = int4 C.X.pts →
      ∀ a : Emb I I', Bijective a.π → CanDivide p q) := by
  have W := spectra_witness P x
  have V := spectra_witness P y
  exact ⟨divides P.restriction W.exterior V.exterior hq,
    divides P.restriction W.complement V.complement hq,
    divides P.restriction W.surgery V.surgery hq,
    fun _ _ i j => divides P.restriction (interior_witness P x i)
      (interior_witness P y j) hq⟩

end Brunnian.CyclicEmbeddings
