module

public import Brunnian.StandardDisk.Formulas
public import Brunnian.Euclidean.Companion
public import Brunnian.Paper.DiskLinks

/-!
# Corollary 4.5 in the ordinary closed four-ball

The supplied standard disk link is kept fixed, with its actual
component images. The formulation for a given Mathlib companion
also keeps its complete parametrization.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Function Set Library KnotUnits StandardDisk
open Appendix (S)
open Manifold
open scoped Manifold ContDiff

variable (g : BoundaryGeometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (t : Surfaces) (r : Rigidity)
    {M : Four} {K : Tubed M} {m : ℕ} {U : Link m}

include g s d l t r

/-- The construction in the round ball for the prescribed companion and
standard disk link. Both systems of satellite coordinates are retained. -/
theorem disk_construction_round (h : Hypothesis11 K) (hm : 2 ≤ m) (u : U.Parallel) :
    ∃ L : ℕ → Link m, Nonempty (Construction K U L) ∧ Link.ExoticFamily L U := by
  obtain ⟨c,T,J,H,D,E,Z,A,B,move,hj,f,p,q,a⟩ :=
    corollary_4_5 g s d l t r h hm (U.parallel_iff.mp u)
  choose L e using fun n => recover_link (a.members n).link
  let C : Construction K U L := ⟨c,T,J,H,D,E,Z,A,B,move,hj,f,p,q,a,e⟩
  let P := g.base.spectrum s d l t r
  exact ⟨L,⟨C⟩,C.exotic P (Relative.standard_relative P g.extend).axis hm u⟩

/-- Exact divisor formulas with the actual normal circles of each disk.
The same family exhibits every relative comparison of Corollary 4.5. -/
theorem corollary_4_5_spectra (h : Hypothesis11 K) (hm : 2 ≤ m) (u : U.Parallel) :
    ∃ L : ℕ → Link m, Link.ExoticFamily L U ∧
      ∀ n, (L n).Formulas (axisFamily m n) := by
  obtain ⟨L,⟨C⟩,b⟩ := disk_construction_round g s d l t r h hm u
  let P := g.base.spectrum s d l t r
  exact ⟨L,b,C.formulas P (Relative.standard_relative P g.extend).axis l.whitney hm⟩

theorem corollary_4_5_round (h : Hypothesis11 K) (hm : 2 ≤ m) (u : U.Parallel) :
    ∃ L : ℕ → Link m, Link.ExoticFamily L U := by
  obtain ⟨L,_,a⟩ := disk_construction_round g s d l t r h hm u
  exact ⟨L,a⟩

/-- An actual prescribed smooth embedding with infinite cyclic group
and nonstandard open complement. -/
theorem corollary_4_5_for_embedding {e : S 2 → S 4}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) (h : Euclidean.Companion he)
    (hm : 2 ≤ m) (u : U.Parallel) :
    ∃ (M : Four) (K : Tubed M) (L : ℕ → Link m), Hypothesis11 K ∧
      (∀ x : S 2, K.tube (Stereo.span (StandardSphere.point x)) = StandardSphere.point (e x)) ∧
      Nonempty (Construction K U L) ∧ Link.ExoticFamily L U := by
  have c := StandardSphere.express_apply (by decide : 2 < 10) e
  have a := (StandardSphere.emb_iff (by decide) (by decide) c).mp he
  obtain ⟨M,hM,_⟩ := standard_round_inputs.sphereModel
  obtain ⟨K,k,hK⟩ := companion_coordinates t g.replace a hM ((Euclidean.companion_iff he c).mp h)
  obtain ⟨L,b⟩ := disk_construction_round g s d l t r hK hm u
  exact ⟨M,K,L,hK,fun x => (k (StandardSphere.point_mem (by decide) x)).trans (c x),b⟩

/-- Corollary 4.5 for any prescribed parallel system in the round ball. -/
theorem corollary_4_5_mathlib (existsK : Euclidean.CompanionExists) (hm : 2 ≤ m)
    (u : U.Parallel) : ∃ L : ℕ → Link m, Link.ExoticFamily L U := by
  obtain ⟨_,K,h⟩ := (companion_iff_mathlib t g.replace).mpr existsK
  exact corollary_4_5_round g s d l t r h hm u

/-- Literal rounded fibers over arbitrary prescribed interior points. -/
theorem corollary_4_5_points (existsK : Euclidean.CompanionExists) (hm : 2 ≤ m)
    (q : Fin m → ℝ × ℝ) (inj : Injective q)
    (small : ∀ i, (q i).1 ^ 2 + (q i).2 ^ 2 < 1) :
    ∃ (U : Link m) (L : ℕ → Link m),
      (∀ i, Subtype.val '' U.component i = Product.round '' Product.fiber (q i)) ∧
      Link.ExoticFamily L U := by
  obtain ⟨U,u,e⟩ := parallel_points (Relative.neat_extension g.extend) q inj small
  obtain ⟨L,h⟩ := corollary_4_5_mathlib g s d l t r existsK hm u
  exact ⟨U,L,e,h⟩

theorem infinite_disk_links_exist_round (existsK : Euclidean.CompanionExists) (m : ℕ)
    (hm : 2 ≤ m) :
    ∃ (U : Link m) (L : ℕ → Link m), U.Parallel ∧ Link.ExoticFamily L U := by
  obtain ⟨U,u⟩ := Link.parallel_exists (Relative.neat_extension g.extend) m
  obtain ⟨L,h⟩ := corollary_4_5_mathlib g s d l t r existsK hm u
  exact ⟨U,L,u,h⟩

end Brunnian.Paper
