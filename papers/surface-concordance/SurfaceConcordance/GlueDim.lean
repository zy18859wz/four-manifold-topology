import SurfaceConcordance.GlueMotion
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The lower-dimensional Sard argument for a compact source with corners.
Use Hausdorff dimension on the finitely many chart images. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open MeasureTheory

theorem lower_dimensional_image {E H M X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (J : ModelWithCorners ℝ E H) [IsManifold J 1 M] [IsManifold (𝓡 n) 1 X]
    (lt : Module.finrank ℝ E < n)
    (f : M → X) (diff : MDifferentiable J (𝓡 n) f)
    (U : Set X) (op : IsOpen U) (ne : U.Nonempty) :
    (U \ range f).Nonempty := by
  by_contra h
  have incl : U ⊆ range f := by
    intro z hz
    by_contra e
    exact h ⟨z,hz,e⟩
  obtain ⟨y,hy⟩ := ne
  let c := chartAt (Euc n) y
  let V := c '' (c.source ∩ U)
  have opV : IsOpen V := c.isOpen_image_source_inter op
  have neV : (interior V).Nonempty := by
    rw [opV.interior_eq]
    exact ⟨_,y,⟨mem_chart_source _ _,hy⟩,rfl⟩
  let D (x : M) := (extChartAt J x).target ∩
    (extChartAt J x).symm ⁻¹' f ⁻¹' (extChartAt (𝓡 n) y).source
  let G (x : M) := extChartAt (𝓡 n) y ∘ f ∘ (extChartAt J x).symm
  have bound (x : M) : dimH (G x '' D x) ≤ Module.finrank ℝ E := by
    have dg : DifferentiableOn ℝ (G x) (D x) := (mdifferentiable_iff.mp diff).2 x y
    exact dg.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq
      (Real.dimH_univ_eq_finrank E))
  obtain ⟨t,cover⟩ := (isCompact_univ (X:=M)).elim_finite_subcover
    (fun x : M => (extChartAt J x).source) (fun x => isOpen_extChartAt_source _)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_extChartAt_source z⟩)
  have sub : V ⊆ ⋃ x ∈ (t : Set M), G x '' D x := by
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    obtain ⟨a,rfl⟩ := incl hz'
    obtain ⟨x,hx,ha⟩ := mem_iUnion₂.mp (cover (mem_univ a))
    refine mem_iUnion₂.mpr ⟨x,hx,extChartAt J x a,⟨(extChartAt J x).map_source ha,?_⟩,?_⟩
    · change f ((extChartAt J x).symm (extChartAt J x a)) ∈ (extChartAt (𝓡 n) y).source
      rw [(extChartAt J x).left_inv ha]
      rw [extChartAt_source]
      exact hz
    · simp only [G,Function.comp_apply,(extChartAt J x).left_inv ha]
      rfl
  have le := dimH_mono sub
  rw [Real.dimH_of_nonempty_interior neV,dimH_bUnion t.finite_toSet.countable] at le
  have imp : Module.finrank ℝ (Euc n) ≤ Module.finrank ℝ E :=
    Nat.cast_le.mp (le.trans (iSup₂_le fun x _ => bound x))
  exact lt.not_ge (by simpa [Euc] using imp)

end SurfaceConcordance.Sum.Glue
