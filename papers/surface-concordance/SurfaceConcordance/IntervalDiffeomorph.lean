import SurfaceConcordance.HeightConfinement
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Compress a given compact deformation into a prescribed open height
interval by postcomposition with a single smooth ambient diffeomorphism. -/
namespace SurfaceConcordance
open scoped Manifold ContDiff
open Set Filter Topology
theorem confine_compact_family {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (F : C(P,X × ℝ)) (U : Set ℝ) (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ D : Diffeomorph (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (X × ℝ) (X × ℝ) ∞,
      (∀ x, D (x,0) = (x,0)) ∧ (∀ z, (D z).1 = z.1) ∧ (∀ t, (D (F t)).2 ∈ U) := by
  let h : C(P,ℝ) := ⟨fun z => (F z).2,continuous_snd.comp F.continuous⟩
  obtain ⟨d,_,_,h0,hmem⟩ := exists_height_confinement h U hU
  exact ⟨(Diffeomorph.refl J X ∞).prodCongr d.toDiffeomorph, fun x => Prod.ext rfl h0,
    fun _ => rfl,hmem⟩
end SurfaceConcordance
