module

public import Brunnian.Paper.Axis
public import Brunnian.Paper.SectionFour
public import Brunnian.Cyclic.Mutual

/-!
# All positive tuples for one fixed open-complement basis

The axis and the identifying map may depend on the tuple. The unlink,
its neighborhoods, the basepoint, the meridian basis and the companion
are held fixed. In particular this gives a family indexed by primes for
which there are no fundamental-group isomorphism embeddings, even when
comparing different models of the complements.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Set Function Library KnotUnits CyclicEmbeddings

abbrev Tuples (m : ℕ) := {p : Fin m → ℕ // ∀ i, 0 < p i}

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting) (t : Surfaces)
    (r : Rigidity) {m : ℕ} {M : Four} {K : Tubed M} {U : LinkData (Fin m)}
    {b : FreeGroup (Fin m) ≃* U.O.π}

include g s d l t r

theorem all_positive_tuples (h : Hypothesis11 K) (hm : 2 ≤ m)
    (un : Spanned U.L (sphere 4)) (hb : MeridianBasis U.O U.u b) :
    ∃ (D : Tuples m → LinkData (Fin m))
      (S : ∀ p, Presented K (axisWord p.val) U (D p)),
      (∀ p, (S p).b = b ∧
        PreservesSphereOrientation (S p).f (sphere 4 \ (S p).t '' int4 handle) ∧
        TheoremAConclusion (D p) U ∧ Spectra (D p) p.val) ∧
      (∀ p q, EmbedsModel (D p) (D q) → CanDivide p.val q.val) ∧
      ∀ p q, (¬∃ σ : Equiv.Perm (Fin m), ∀ i, q.val (σ i) = p.val i) →
        Different (D p) (D q) ∧ ((¬ EmbedsModel (D p) (D q)) ∨ ¬ EmbedsModel (D q) (D p)) := by
  have hm' : 2 ≤ Nat.card (Fin m) := by simpa using hm
  choose D S a using fun p : Tuples m =>
    construct_A g t s d l r h un hb hm' (BrunnianWord.axis hm p.property)
  have x (p : Tuples m) :=
    theorem_4_4 g s d l t r (S p) hm p.property h
  refine ⟨D,S,fun p => ⟨(a p).1,(a p).2.1,(a p).2.2,x p⟩,
    fun p q e => e.divisibility (g.spectrum s d l t r) (x p) (x q) q.property,?_⟩
  intro p q ne
  exact ⟨theorem_B_distinct g s d l t r hm p.property q.property h h (S p) (S q) ne,
    one_direction_excluded (g.spectrum s d l t r) (x p) (x q) p.property q.property ne⟩

/-- The embedding observation after Theorem B, simultaneously for every
prime and all choices among the four models. -/
theorem prime_family (h : Hypothesis11 K) (hm : 2 ≤ m) :
    ∃ (U : LinkData (Fin m)) (D : Nat.Primes → LinkData (Fin m)),
      (∀ p, TheoremAConclusion (D p) U ∧ Spectra (D p) (fun _ => p.val)) ∧
      Pairwise fun p q => Different (D p) (D q) ∧ ¬ EmbedsModel (D p) (D q) := by
  let P := g.spectrum s d l t r
  let R := P.links.recognition
  obtain ⟨U,un,_,v⟩ := standard_link R.basis R.morse R.link R.std (Fin m)
  obtain ⟨b,hb⟩ := U.open_basis R.link R.shapes.capFace v
  obtain ⟨D,_,z,_,ne⟩ := all_positive_tuples g s d l t r h hm un hb
  let F (p : Nat.Primes) : Tuples m := ⟨fun _ => p.val,fun _ => p.property.pos⟩
  refine ⟨U,D ∘ F,fun p => (z (F p)).2.2,?_⟩
  intro p q e
  have u : p.val ≠ q.val := fun v => e (Subtype.ext v)
  refine ⟨(ne (F p) (F q) ?_).1,prime_excluded (by omega) p.property q.property u P
    (z (F p)).2.2.2 (z (F q)).2.2.2⟩
  rintro ⟨σ,k⟩
  exact u (k ⟨0,by omega⟩).symm

end Brunnian.Paper
