module

public import Brunnian.Library.Satellites
public import Brunnian.Bing.Exact
public import Brunnian.Bing.Ends
public import Brunnian.Bicollar.Main
public import Brunnian.Rounding.Main

/-!
# The explicit two-component pattern

First compute the word in the complement of any rounded pattern, without
a knot hypothesis. Then apply Theorem A to the geometric Bing double.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Library KnotUnits

theorem Library.Geometry.pattern (g : Geometry)
    (b : Bing.SmoothingThree) : Bing.PatternInputs :=
  ⟨Bing.standard_ends g.disks,b,Bing.standard_cut_inputs g.disks g.cut SphereTopology.sphere_three SphereTopology.sphere_four⟩

namespace Paper

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting) (t : Surfaces)
    (r : Rigidity) (b : Bing.SmoothingThree)
    {M : Four} {K : Tubed M} {P : Bing.Parameters} {D : Bing.Disks}

include g s d t b in
theorem bing_axis (R : Bing.Rounding P D) (L : LinkData (Fin 2)) (e : L.L = R.surface) :
    IsEmb Round.h handle (int4 L.O.pts) ∧
    ∃ m : FreeGroup (Fin 2) ≃* L.O.π, MeridianBasis L.O L.u m ∧
      Represents L.O Round.h (m (FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)) := by
  let A := g.recognition s d t
  have ht := R.open_tube A.link A.shapes e
  rw [← Bing.word_formula]
  exact ⟨ht,R.read (g.pattern b) A e ht⟩

include g s d l t r b

theorem bing_double (R : Bing.Rounding P D) (h : Hypothesis11 K) :
    ExoticBrunnian (R.double K) R.surface :=
  R.brunnian (g.theoremA s d l t r) (g.pattern b) h

theorem bing_double_exact (h : Hypothesis11 K)
    (P : Bing.Parameters) (D : Bing.Disks) (W : Fin 2 → Region) (hw : ∀ i, IsOpen (W i))
    (hj : ∀ i, P.joints D i ⊆ W i) :
    ∃ R : Bing.Rounding P D, (∀ i, closure (R.U i) ⊆ W i) ∧
      Bing.ExactClasp P D R.pattern ∧
      (∀ i, IsEmb Bing.realProjection (R.pattern i) (plane 4)) ∧
      ExoticBrunnian (R.double K) R.surface :=
  Bing.bing_double_exact (g.theoremA s d l t r) (g.pattern b)
    Bing.standard_straightening h P D W hw hj

theorem bing_doubles_exist (e : CompanionExists)
    (P : Bing.Parameters) (D : Bing.Disks) :
    ∃ (M : Four) (K : Tubed M) (R : Bing.Rounding P D) (U L : LinkData (Fin 2)),
      Hypothesis11 K ∧ U.L = R.surface ∧ L.L = R.double K ∧ TheoremAConclusion L U :=
  Bing.bing_doubles_exist (g.theoremA s d l t r) (g.pattern b)
    Bing.standard_straightening e P D

end Paper
end Brunnian
