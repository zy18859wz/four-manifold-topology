module

public import Brunnian.Cyclic.Recovery

/-!
# Infinite families of sphere links

The comparison has no condition on the behavior of a diffeomorphism on
peripheral data. The companions may even vary between the two links.
The existence assertion uses a single companion and a fixed marked unlink.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {m : ℕ} {p q : Fin m → ℕ} {M N : Four} {K : Tubed M} {J : Tubed N}
    {U D U' D' : LinkData (Fin m)}

structure LinkSpectra (D : LinkData (Fin m)) (p : Fin m → ℕ) : Prop where
  exterior : Nonempty (SpectrumWitness D.X p)
  complement : Nonempty (SpectrumWitness D.O p)
  surgery : Nonempty (SpectrumWitness D.Y p)

theorem Satellite.linkSpectra (S : Satellite K (axisWord p) U D) (P : SpectrumInputs)
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (h : Hypothesis11 K) : LinkSpectra D p := by
  let R := P.links.recognition
  obtain ⟨b,hb,_,hx⟩ := S.exact_data P hm hp h
  obtain ⟨j,_,bj⟩ := D.in_open R.link R.shapes.capFace
  obtain ⟨k,bk,he,_⟩ := D.in_surgery R.basis.surgery R.std
  have ho := D.oriented R.link P.restriction.dimension
  exact ⟨hx.witness ho,⟨D.X,b,j,bj,ho,hx,hx.open_complement R P.restriction j bj⟩,
    ⟨D.X,b,k,bk,ho,hx,S.surgery_exact P hm hp h.2.1 hb hx k bk he⟩⟩

theorem LinkSpectra.different (a : LinkSpectra D p) (b : LinkSpectra D' q)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hne : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i) : Different D D' := by
  obtain ⟨⟨x⟩,⟨o⟩,⟨y⟩⟩ := a
  obtain ⟨⟨x'⟩,⟨o'⟩,⟨y'⟩⟩ := b
  have ho := o.distinct o' hp hq hne
  exact ⟨x.distinct x' hp hq hne,ho,y.distinct y' hp hq hne,
    fun e => ho (D.pair_complement D' e)⟩

/-- The precise comparison in Theorem B. -/
theorem theorem_B_distinct (P : SpectrumInputs) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (h : Hypothesis11 K) (h' : Hypothesis11 J)
    (S : Satellite K (axisWord p) U D) (T : Satellite J (axisWord q) U' D')
    (hne : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i) : Different D D' :=
  (S.linkSpectra P hm hp h).different (T.linkSpectra P hm hq h') hp hq hne

/-- An infinite family with explicit exponent data and no ordering condition
on equivalences of pairs. -/
structure SphereFamily (D U : ℕ → LinkData (Fin m)) : Prop where
  exotic : ∀ n, TheoremAConclusion (D n) (U n)
  spectra : ∀ n, Spectra (D n) (axisFamily m n)
  distinct : Pairwise fun i j => Different (D i) (D j)

theorem sphere_family (P : SpectrumInputs) (hm : 2 ≤ m)
    {D U : ℕ → LinkData (Fin m)} {K : ℕ → Tubed M}
    (h : ∀ n, Hypothesis11 (K n))
    (S : ∀ n, Satellite (K n) (axisWord (axisFamily m n)) (U n) (D n)) :
    SphereFamily D U := by
  refine ⟨fun n => theorem_A P.links (S n) (h n) (by simpa using hm)
      (.axis hm (axisFamily_pos _ _)),
    fun n => theorem_4_4 P (S n) hm (axisFamily_pos _ _) (h n),?_⟩
  intro i j hij
  apply theorem_B_distinct P hm (axisFamily_pos _ _) (axisFamily_pos _ _) (h i) (h j) (S i) (S j)
  rintro ⟨σ,he⟩
  exact hij (axisFamily_eq_of_perm hm σ he)

/-- Theorem B. Vary only the axis in a single marked unlink. -/
theorem theorem_B (P : SpectrumInputs) (signs : DiskSigns) (h : Hypothesis11 K)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ (U : LinkData (Fin m)) (b : FreeGroup (Fin m) ≃* U.X.π)
      (D : ℕ → LinkData (Fin m)),
      (∀ n, ∃ S : Satellite K (axisWord (axisFamily m n)) U (D n), S.b = b ∧ S.Positive) ∧
      SphereFamily D (fun _ => U) := by
  let A := P.links
  let R := A.recognition
  obtain ⟨U,un,_,b,hb⟩ := standard_link R.basis R.morse R.link R.std (Fin m)
  choose D S hS using fun n => positive_satellite A.satellite.axis signs
    A.essential.lift.dimension A.essential.lift.circles K h.1 un b hb (axisWord (axisFamily m n))
  exact ⟨U,b,D,fun n => ⟨S n,hS n⟩,sphere_family P hm (K := fun _ => K) (fun _ => h) S⟩

theorem infinite_links_exist (P : SpectrumInputs) (signs : DiskSigns)
    (existsK : CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (D : ℕ → LinkData (Fin m)) (U : LinkData (Fin m)), SphereFamily D (fun _ => U) := by
  obtain ⟨M,K,h⟩ := existsK
  obtain ⟨U,_,D,_,fam⟩ := theorem_B P signs h m hm
  exact ⟨D,U,fam⟩

/-- Neither direction admits a smooth embedding inducing a π₁-isomorphism. -/
def Incomparable (M N : Four) : Prop :=
  (∀ a : Emb M N, ¬Bijective a.π) ∧ (∀ a : Emb N M, ¬Bijective a.π)

theorem SpectrumWitness.incomparable {r s : ℕ}
    (a : Nonempty (SpectrumWitness M (fun _ : Fin m => r)))
    (b : Nonempty (SpectrumWitness N (fun _ : Fin m => s)))
    (P : RestrictionInputs) (hm : 2 ≤ m) (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) :
    Incomparable M N := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  exact ⟨x.prime y P hm hr hs hne,y.prime x P hm hs hr hne.symm⟩

/-- The embedding application following Theorem B, also for the closed surgeries. -/
theorem prime_embeddings (P : SpectrumInputs) (hm : 2 ≤ m) {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (h : Hypothesis11 K) (h' : Hypothesis11 J)
    (S : Satellite K (axisWord (fun _ => r)) U D)
    (T : Satellite J (axisWord (fun _ => s)) U' D') :
    Incomparable D.X D'.X ∧ Incomparable D.O D'.O ∧ Incomparable D.Y D'.Y := by
  have a := S.linkSpectra P hm (fun _ => hr.pos) h
  have b := T.linkSpectra P hm (fun _ => hs.pos) h'
  exact ⟨SpectrumWitness.incomparable a.exterior b.exterior P.restriction hm hr hs hne,
    SpectrumWitness.incomparable a.complement b.complement P.restriction hm hr hs hne,
    SpectrumWitness.incomparable a.surgery b.surgery P.restriction hm hr hs hne⟩

end Brunnian
