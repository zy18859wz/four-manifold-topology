module

public import Brunnian.Relative.Spectrum

/-!
# Infinite relative families

For a standard disk system the chart identifying both copies with
hemispheres is fixed once. Capping is the literal union in this chart.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {m : ℕ} {p q : Fin m → ℕ} {M : Four} {K : Tubed M}
    {Δ L L' : Fin m → Region} {Z Z' : Four} {D D' : LinkData (Fin m)}

namespace Relative

structure DifferentDisks (L L' : Fin m → Region) (Z Z' : Four) : Prop where
  exterior : ¬ Diffeomorphic Z.pts Z'.pts
  interior : ¬ Diffeomorphic (int4 Z.pts) (int4 Z'.pts)
  complement : ¬ Diffeomorphic (openDisks L) (openDisks L')
  pair : ¬ PairDiff (disk 4) L L'

theorem DifferentDisks.any_exteriors (h : DifferentDisks L L' Z Z') {A A' : Four}
    (ha : Diffeomorphic (int4 A.pts) (openDisks L))
    (ha' : Diffeomorphic (int4 A'.pts) (openDisks L')) :
    (¬ Diffeomorphic A.pts A'.pts) ∧ ¬ Diffeomorphic (int4 A.pts) (int4 A'.pts) := by
  have no : ¬ Diffeomorphic (int4 A.pts) (int4 A'.pts) :=
    fun e => h.complement (ha.symm.trans (e.trans ha'))
  exact ⟨fun ⟨f,hf⟩ => no ⟨f,hf.on_inside 4⟩,no⟩

theorem DiskSpectra.distinct (a : DiskSpectra Z D p) (b : DiskSpectra Z' D' q)
    (Q : ProductInputs) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hne : ¬∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i)
    (f : DiskConclusion Δ L Z) (g : DiskConclusion Δ L' Z') : DifferentDisks L L' Z Z' := by
  obtain ⟨A⟩ := a.compact.witness
  obtain ⟨B⟩ := b.compact.witness
  obtain ⟨I,_,_,hi,_⟩ := Q.collar Z
  obtain ⟨J,_,_,hj,_⟩ := Q.collar Z'
  obtain ⟨A'⟩ := (a.interior hi).witness
  obtain ⟨B'⟩ := (b.interior hj).witness
  have no := A'.distinct B' hp hq hne
  rw [hi,hj] at no
  have no' : ¬ Diffeomorphic (openDisks L) (openDisks L') :=
    fun e => no (f.interior.trans (e.trans g.interior.symm))
  exact ⟨A.distinct B hp hq hne,no,no',fun e => no' (open_of_pair e f.exterior.1)⟩

/-- Uniform version for all positive tuples and any one choice of standard chart. -/
theorem disk_member (P : SpectrumInputs) (R : Inputs) (h : Hypothesis11 K)
    (c : StandardChart Δ) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) :
    ∃ (J : Tubed M) (U D : LinkData (Fin m)) (_S : Satellite J (axisWord p) U D)
      (L : Fin m → Region) (Z : Four),
      Hypothesis11 J ∧ DiskConclusion Δ L Z ∧
      (c.double R.axis.disk).capWith Δ L = D.L ∧ DiskSpectra Z D p := by
  obtain ⟨J,U,D,S,L,Z,j,hJ,d,e,hj,bj,sub⟩ := geometry R c h _ (.axis hm hp)
  exact ⟨J,U,D,S,L,Z,hJ,d,e,disk_spectra P hJ hm hp S j hj bj sub⟩

structure DiskFamily (Δ : Fin m → Region) (L : ℕ → Fin m → Region) (Z : ℕ → Four) : Prop where
  members : ∀ n, DiskConclusion Δ (L n) (Z n)
  distinct : Pairwise fun i j => DifferentDisks (L i) (L j) (Z i) (Z j)
  capped : ∃ (c : DoubleChart) (D U : ℕ → LinkData (Fin m)),
    (∀ n, c.capWith Δ (L n) = (D n).L) ∧ SphereFamily D U ∧
      ∀ n, DiskSpectra (Z n) (D n) (axisFamily m n)

end Relative
open Relative

/-- Corollary 4.5. All relative statements fix the entire boundary of the ball.
The obstruction to equivalence permits even an arbitrary boundary action. -/
theorem corollary_4_5 (P : SpectrumInputs) (R : Relative.Inputs) (h : Hypothesis11 K)
    (hm : 2 ≤ m) (d : StandardDisks Δ) :
    ∃ (L : ℕ → Fin m → Region) (Z : ℕ → Four), DiskFamily Δ L Z := by
  obtain ⟨c⟩ := d
  choose J U D S L Z H using fun n => disk_member P R h c hm (axisFamily_pos _ n)
  have x (n : ℕ) := (H n).2.2.2
  have y (n : ℕ) := (H n).2.1
  refine ⟨L,Z,y,?_,c.double R.axis.disk,D,U,fun n => (H n).2.2.1,
    sphere_family P hm (K := J) (fun n => (H n).1) S,x⟩
  intro i j hij
  refine (x i).distinct (x j) P.links.recognition.product
    (axisFamily_pos _ _) (axisFamily_pos _ _) ?_ (y i) (y j)
  rintro ⟨σ,e⟩
  exact hij (axisFamily_eq_of_perm hm σ e)

theorem corollary_4_5_parallel (P : SpectrumInputs) (R : Relative.Inputs)
    (E : NeatExtension) (h : Hypothesis11 K) (hm : 2 ≤ m) (d : ParallelDisks Δ) :
    ∃ (L : ℕ → Fin m → Region) (Z : ℕ → Four), DiskFamily Δ L Z :=
  corollary_4_5 P R h hm (d.standard E)

/-- The companion existence input only enters this consequence. -/
theorem infinite_disk_links_exist (P : SpectrumInputs) (R : Relative.Inputs)
    (existsK : CompanionExists) (hm : 2 ≤ m) (d : StandardDisks Δ) :
    ∃ (L : ℕ → Fin m → Region) (Z : ℕ → Four), DiskFamily Δ L Z := by
  obtain ⟨M,K,h⟩ := existsK
  exact corollary_4_5 P R h hm d

end Brunnian
