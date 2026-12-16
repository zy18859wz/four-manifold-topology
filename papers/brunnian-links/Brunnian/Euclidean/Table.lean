module

public import Brunnian.Euclidean.Cyclic
public import Brunnian.Euclidean.Families

/-!
# An intrinsic version of Theorem 4.4 for the open complement

Choose the embedded two-knot, a satellite presentation and any round
sphere link parametrizing its image. All loops in the signed formula
are measured on the unmarked open complement itself. The families from
Theorem B have this formula with the stated axis sequence.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix Euclidean Classifying Library KnotUnits Manifold
open scoped Manifold ContDiff

variable {m n : ℕ} {L : Link 2 m} {B : Link 2 n} {p : Fin m → ℕ}
    {M : Four} {K : Tubed M} {U D : LinkData (Fin m)} {e : S 2 → S 4}

theorem Appendix.Link.SatelliteFamily.tables {J : ℕ → Link 2 m} {A : Link 2 m}
    (h : Link.SatelliteFamily J A) (W : Whitney) (H : FirstHurewicz) (n : ℕ) :
    (J n).DivisorTable (axisFamily m n) := by
  obtain ⟨C,_,v,_⟩ := (h.individual n).models
  exact Link.table v W H (h.spectra n C v).complement

namespace Paper

theorem invariant_mathlib (t : Surfaces) (r : SmoothReplacement) (W : Whitney)
    (H : FirstHurewicz) (f : L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ B.domain) :
    singularPush (⟨f,f.continuous⟩ : C(L.Complement,B.Complement)) L.cyclic = B.cyclic := by
  obtain ⟨D,v⟩ := L.realize_coordinates t r
  obtain ⟨U,u⟩ := B.realize_coordinates t r
  exact Link.cyclic_invariant v u W H f

theorem integral_meridians_mathlib (t : Surfaces) (r : SmoothReplacement)
    (v : CollaredVanKampen) (a : AlexanderCharacter) (H : FirstHurewicz) (L : Link 2 m) :
    L.IntegralBasis := by
  obtain ⟨D,e⟩ := L.realize_coordinates t r
  exact Link.integral_basis_of_faces e H (integral_meridian_bases v a H D).2.1

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (t : Surfaces) (r : Rigidity) (H : FirstHurewicz)

include g s d l t r H

theorem theorem_4_4_mathlib (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (k : Companion he) (c : Coordinates K e)
    (z : Presented K (axisWord p) U D) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (v : L.coordinates = D.L) : L.DivisorTable p :=
  Link.table v l.whitney H
    (theorem_4_4 g s d l t r z hm hp ((c.hypothesis t he).mpr k)).complement

theorem all_open_tables (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (k : Companion he) (c : Coordinates K e)
    {A : Link 2 m} {x : A.Complement}
    {φ : FreeGroup (Fin m) ≃* FundamentalGroup A.Complement x}
    (un : A.IsUnlink) (b : A.SmoothBasis x φ) (hm : 2 ≤ m) :
    ∃ J : (Fin m → ℕ) → Link 2 m, ∀ p, (∀ i, 0 < p i) →
      PositiveImage K A x φ (axisWord p) (J p) ∧
      (J p).ExoticSatellite A ∧ (J p).DivisorTable p := by
  classical
  have h (p : Fin m → ℕ) : ∃ L : Link 2 m, (∀ i, 0 < p i) →
      PositiveImage K A x φ (axisWord p) L ∧ L.ExoticSatellite A ∧ L.DivisorTable p := by
    by_cases hp : ∀ i, 0 < p i
    · obtain ⟨L,q,u⟩ := construct_A_mathlib g s d l t r he k c un b hm (.axis hm hp)
      refine ⟨L,fun _ => ⟨q,u,?_⟩⟩
      obtain ⟨_,_,_,_,z,v,_⟩ := q
      exact theorem_4_4_mathlib g s d l t r H he k c z hm hp v
    · exact ⟨A,fun j => False.elim (hp j)⟩
  choose J hJ using h
  exact ⟨J,hJ⟩

end Paper
end Brunnian
