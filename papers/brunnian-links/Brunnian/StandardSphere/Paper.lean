module

public import Brunnian.StandardSphere.Family
public import Brunnian.StandardSphere.DiskMotion
public import Brunnian.Euclidean.Companion
public import Brunnian.Paper.SectionThree
public import Brunnian.Paper.SectionFour

/-!
# Theorems A and B on round spheres

The two existence statements use the smooth embedding formulation of
the companion hypothesis. The construction statements keep the original
component images and the indexing of the positive satellite axes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Function Set Library KnotUnits Appendix
open scoped Manifold ContDiff

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting) (t : Surfaces)
    (r : Rigidity)
    {M N : Four} {K : Tubed M} {J : Tubed N} {m : ℕ}

include g s d l t r

/-- Theorem A with any enumeration of the finite label set. -/
theorem theorem_A_round_labels {ι : Type} [Finite ι] {w : FreeGroup ι} {U D : LinkData ι}
    (A : Presented K w U D) (h : Hypothesis11 K)
    (hm : 2 ≤ Nat.card ι) (hw : BrunnianWord w) (e : Fin m ≃ ι) :
    ∃ L V : Link 2 m, L.coordinates = D.L ∘ e ∧ V.coordinates = U.L ∘ e ∧
      L.ExoticBrunnian V :=
  ((theorem_A g s d l t r A h hm hw).exotic.relabel e).mathlib

/-- The labelled links in Theorem A have the exact coordinate images of the presentation. -/
theorem theorem_A_round {w : FreeGroup (Fin m)} {U D : LinkData (Fin m)}
    (A : Presented K w U D) (h : Hypothesis11 K) (hm : 2 ≤ m) (hw : BrunnianWord w) :
    ∃ L V : Link 2 m, L.coordinates = D.L ∧ V.coordinates = U.L ∧ L.ExoticBrunnian V :=
  (theorem_A g s d l t r A h (by simpa using hm) hw).mathlib

theorem exotic_links_exist_round (existsK : Euclidean.CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ L V : Link 2 m, L.ExoticBrunnian V := by
  obtain ⟨D,U,h⟩ := exotic_links_exist g s d l t r
    ((companion_iff_mathlib t g.replace).mpr existsK) m hm
  obtain ⟨L,V,_,_,p⟩ := h.mathlib
  exact ⟨L,V,p⟩

/-- Distinct exponent multisets forbid any diffeomorphism of the ambient
round sphere carrying the first support to the second. -/
theorem theorem_B_distinct_round {p q : Fin m → ℕ} {U D V' C : LinkData (Fin m)}
    (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : Hypothesis11 K) (h' : Hypothesis11 J)
    (A : Presented K (axisWord p) U D) (B : Presented J (axisWord q) V' C)
    (hne : ¬ ∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i)
    {L V : Link 2 m} (e : L.coordinates = D.L) (f : V.coordinates = C.L) :
    ¬ ∃ a : S 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ S 4, a '' L.support = V.support := by
  intro a
  have p' := (L.pair_iff V (by decide)).mp a
  rw [e,f] at p'
  exact (theorem_B_distinct g s d l t r hm hp hq h h' A B hne).pair p'

/-- The same companion and marked unlink realize every member of the family. -/
theorem theorem_B_round (h : Hypothesis11 K) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (U : LinkData (Fin m)) (b : FreeGroup (Fin m) ≃* U.X.π)
      (D : ℕ → LinkData (Fin m)) (L : ℕ → Link 2 m) (V : Link 2 m),
      (∀ n, ∃ A : Satellite K (axisWord (axisFamily m n)) U (D n), A.b = b ∧ A.Positive) ∧
      (∀ n, (L n).coordinates = (D n).L) ∧ V.coordinates = U.L ∧ Link.ExoticFamily L V := by
  obtain ⟨U,b,D,axes,fam⟩ := theorem_B g s d l t r h m hm
  obtain ⟨L,V,hL,hV,p⟩ := fam.mathlib
  exact ⟨U,b,D,L,V,axes,hL,hV,p⟩

theorem infinite_links_exist_round (existsK : Euclidean.CompanionExists) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (L : ℕ → Link 2 m) (V : Link 2 m), Link.ExoticFamily L V := by
  obtain ⟨D,U,h⟩ := infinite_links_exist g s d l t r
    ((companion_iff_mathlib t g.replace).mpr existsK) m hm
  obtain ⟨L,V,_,_,p⟩ := h.mathlib
  exact ⟨L,V,p⟩

end Brunnian.Paper
