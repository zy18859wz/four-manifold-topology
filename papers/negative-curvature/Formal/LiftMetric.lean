module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

open Set Topology
open scoped Manifold ContDiff
local notation "JM" => 𝓘(ℝ,Euc4)

/-- A continuous map preserving distances in a neighborhood of every point is
nonexpanding on the endpoints of each distance-realizing segment. -/
theorem compare_segment {X Y : Type} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (h : ∀ x, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∀ u ∈ U, ∀ v ∈ U, dist (f u) (f v) = dist u v)
    (x y : X) (c : unitInterval → X) (hx : c 0 = x) (hy : c 1 = y)
    (hs : ∀ s t, dist (c s) (c t) = dist x y * |(s:ℝ) - t|) :
    dist (f x) (f y) ≤ dist x y := by
  have hc : Continuous c := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨dist x y,dist_nonneg⟩) ?_).continuous
    intro s t
    rw [hs]
    change dist x y * _ ≤ dist x y * dist (s:ℝ) (t:ℝ)
    rw [Real.dist_eq]
  choose U hU ho he using h
  obtain ⟨t,h₀,hm,⟨N,hN⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun z => (ho z).preimage hc) (fun s _ => mem_iUnion.mpr ⟨c s,hU (c s)⟩)
  have claim (n : ℕ) : dist (f x) (f (c (t n))) ≤ dist x y * (t n : ℝ) := by
    induction n with
    | zero => simp [h₀,hx]
    | succ n ih =>
      obtain ⟨z,hz⟩ := ht n
      have hs₁ := hm n.le_succ
      apply (dist_triangle (f x) (f (c (t n))) _).trans
      rw [he z _ (hz ⟨le_rfl,hs₁⟩) _ (hz ⟨hs₁,le_rfl⟩), hs,
        abs_of_nonpos (sub_nonpos.mpr (show (t n : ℝ) ≤ (t (n+1) : ℝ) from hs₁))]
      linarith
  simpa [hN N le_rfl, hy] using claim N

namespace LiftedMetric
variable {M X Y : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold JM ∞ M]
  [MetricSpace X] [MetricSpace Y]
  {m : SmoothMetric M} {p : X → M} {q : Y → M}

theorem nonexpand (h : LiftedMetric m p) (k : LiftedMetric m q)
    (f : X → Y) (hf : Continuous f) (hp : ∀ x, q (f x) = p x) (x y : X) :
    dist (f x) (f y) ≤ dist x y := by
  obtain ⟨c,hx,hy,hs⟩ := h.segments x y
  refine compare_segment ?_ x y c hx hy hs
  intro z
  obtain ⟨U,hU,hu⟩ := h.locally z
  obtain ⟨V,hV,hv⟩ := k.locally (f z)
  obtain ⟨W,hw,ho,hz⟩ := mem_nhds_iff.mp (Filter.inter_mem hU
    (hf.continuousAt.preimage_mem_nhds hV))
  refine ⟨W,hz,ho,?_⟩
  intro a ha b hb
  have e := hv (f a) (hw ha).2 (f b) (hw hb).2
  rw [hp, hp, ← hu a (hw ha).1 b (hw hb).1] at e
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal e

theorem isometry (h : LiftedMetric m p) (k : LiftedMetric m q)
    (f : X ≃ₜ Y) (hp : ∀ x, q (f x) = p x) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  refine (h.nonexpand k _ f.continuous hp x y).antisymm ?_
  have hinv (y : Y) : p (f.symm y) = q y := by rw [← hp, f.apply_symm_apply]
  simpa using k.nonexpand h _ f.symm.continuous hinv (f x) (f y)

end LiftedMetric

/-- Deck isometry follows from local metric agreement and existence of segments. -/
theorem lifted_isometric : OnLifted (fun d => ∀ a, Isometry (d.ρ a)) := by
  intro G M X _ _ _ _ _ _ _ _ _ m hm d hd a
  exact hd.isometry hd (d.ρ a) (d.project a)

end Niu
