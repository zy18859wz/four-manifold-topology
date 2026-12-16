module

public import Brunnian.Euclidean.Prescribed
public import Brunnian.Paper.SectionFour

/-!
# Infinitely many satellites of one round sphere embedding

We may prescribe the unlink, the basepoint, and its smooth meridional
basis. The companion tube and comparison path are fixed for every
axis in the sequence. All smooth identifications have positive sign.
The output includes all tubular choices on the image links.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix StandardSphere Library KnotUnits Manifold CategoryTheory
open scoped Manifold ContDiff

variable {m : ℕ} {A : Link 2 m} {U : LinkData (Fin m)}
    {M : Four} {K : Tubed M} {e : S 2 → S 4}

def Euclidean.PositiveFamily (K : Tubed M) (A : Link 2 m) (x : A.Complement)
    (φ : FreeGroup (Fin m) ≃* FundamentalGroup A.Complement x)
    (L : ℕ → Link 2 m) : Prop :=
  ∃ (U : LinkData (Fin m)) (D : ℕ → LinkData (Fin m)) (u : A.coordinates = U.L)
    (a : FundamentalGroupoid.mk ((A.modelOf U u).homeo x) ≅ U.O.obj),
    ∀ n, (L n).coordinates = (D n).L ∧
      ∃ S : Presented K (axisWord (axisFamily m n)) U (D n),
        S.b = φ.trans (Link.comparison u x a) ∧
        PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle)

namespace Paper
open Euclidean

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (t : Surfaces) (r : Rigidity)
    {x : A.Complement} {φ : FreeGroup (Fin m) ≃* FundamentalGroup A.Complement x}

include g s d l t r

theorem prescribed_family (h : Hypothesis11 K) (un : Spanned U.L (sphere 4))
    {b : FreeGroup (Fin m) ≃* U.O.π} (hb : MeridianBasis U.O U.u b) (hm : 2 ≤ m) :
    ∃ D : ℕ → LinkData (Fin m), SphereFamily D (fun _ => U) ∧
      ∀ n, ∃ S : Presented K (axisWord (axisFamily m n)) U (D n),
        S.b = b ∧ PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle) := by
  choose D S a pos using fun n =>
    satellite_on_word g t s.collar l.circles K h.1 un hb (axisWord (axisFamily m n))
  refine ⟨D,⟨fun n => theorem_A g s d l t r (S n) h (by simpa using hm)
    (.axis hm (axisFamily_pos _ _)),
    fun n => theorem_4_4 g s d l t r (S n) hm (axisFamily_pos _ _) h,?_⟩,
    fun n => ⟨S n,a n,pos n⟩⟩
  intro i j ne
  apply theorem_B_distinct g s d l t r hm (axisFamily_pos _ _) (axisFamily_pos _ _)
    h h (S i) (S j)
  rintro ⟨σ,q⟩
  exact ne (axisFamily_eq_of_perm hm σ q)

theorem theorem_B_mathlib (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (k : Companion he) (c : Coordinates K e) (un : A.IsUnlink)
    (b : A.SmoothBasis x φ) (hm : 2 ≤ m) :
    ∃ L : ℕ → Link 2 m, PositiveFamily K A x φ L ∧ Link.SatelliteFamily L A := by
  obtain ⟨U,u⟩ := A.realize_coordinates t g.replace
  obtain ⟨a⟩ := LocalGenerator.paths ((A.modelOf U u).homeo x) U.O.base
  have ub := (Link.basis_comparison u x a φ).mp b
  have sp : Spanned U.L (sphere 4) := by rw [← u]; exact A.isUnlink_iff.mp un
  obtain ⟨D,h,j⟩ := prescribed_family g s d l t r ((c.hypothesis t he).mpr k) sp ub hm
  choose L v using fun i => (link_iff (D i).L).mp (h.exotic i).exotic.link
  exact ⟨L,⟨U,D,u,a,fun n => ⟨v n,j n⟩⟩,h.satellites (g.spectrum s d l t r) v u⟩

theorem families_on_unlink (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (k : Companion he) (un : A.IsUnlink) (hm : 2 ≤ m) :
    ∃ (M : Four) (K : Tubed M) (x : A.Complement) (φ : FreeGroup (Fin m) ≃*
      FundamentalGroup A.Complement x) (L : ℕ → Link 2 m),
      Coordinates K e ∧ A.SmoothBasis x φ ∧ PositiveFamily K A x φ L ∧
      Link.SatelliteFamily L A := by
  obtain ⟨B,J,c⟩ := choose_coordinates t g.replace he
  obtain ⟨U,u⟩ := A.realize_coordinates t g.replace
  let z : A.Complement := (A.modelOf U u).homeo.symm U.O.base
  obtain ⟨b,hb⟩ := un.smooth_basis (g.recognition s d t) z
  obtain ⟨L,p,H⟩ := theorem_B_mathlib g s d l t r he k c un hb hm
  exact ⟨B,J,z,b,L,c,hb,p,H⟩

theorem infinite_links_exist_mathlib (existsK : Euclidean.CompanionExists) (m : ℕ)
    (hm : 2 ≤ m) : ∃ (L : ℕ → Link 2 m) (A : Link 2 m), Link.SatelliteFamily L A := by
  obtain ⟨_,_,h⟩ := infinite_links_exist g s d l t r
    ((companion_iff_mathlib t g.replace).mpr existsK) m hm
  obtain ⟨L,A,v,u,_⟩ := h.mathlib
  exact ⟨L,A,h.satellites (g.spectrum s d l t r) v u⟩

end Paper
end Brunnian
