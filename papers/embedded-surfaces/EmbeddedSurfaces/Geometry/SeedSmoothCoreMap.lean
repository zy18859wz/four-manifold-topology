import EmbeddedSurfaces.Geometry.SeedTubeDiffeomorph
import EmbeddedSurfaces.Geometry.RoundOrientationChart
import EmbeddedSurfaces.Geometry.MarkedRimRoutes
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.Thickening

/-! Smooth parametrized representatives of the actual vertical cores.
The homotopy stays in the chosen open strip. Injectivity of the smooth
representative is a separate issue. -/
noncomputable section
open Set Function Filter Topology Manifold ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.SmoothCoreMap
variable (g : ℕ)
private def pole : StandardSphere 4 := RoundOrientationChart.chart 4 0
private def coords : Euclid 4 ≃L[ℝ] Puncture.Four := ContinuousLinearEquiv.ofFinrankEq
  (by simp [Puncture.Four,Module.finrank_prod])
private def ambient (x : Space) : StandardSphere 4 := (Rim.puncture pole coords).symm (x,0)
private theorem ambient_smooth : ContMDiff 𝓘(ℝ,Space) (𝓡 4) ∞ ambient := by
  let : Fact (Module.finrank ℝ (Euclid 5)=4+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 4 pole
  have mem : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
    IsManifold.subset_maximalAtlas (show e ∈ atlas (Euclid 4) (StandardSphere 4) from ⟨pole,rfl⟩)
  have h : ContMDiffOn 𝓘(ℝ,Puncture.Four) (𝓡 4) ∞ (Rim.puncture pole coords).symm (Rim.puncture pole coords).target :=
    (contMDiffOn_symm_of_mem_maximalAtlas mem).comp coords.symm.contDiff.contMDiff.contMDiffOn inter_subset_right
  rw [Rim.puncture_target,contMDiffOn_univ] at h
  exact h.comp (contMDiff_id.prodMk_space contMDiff_const)

/-- Smooth projection to the actual parameter surface on an open Euclidean
neighborhood of the whole surface. -/
theorem smooth_retraction : ∃ (U : Set Space) (r : Space → surface g), IsOpen U ∧
    surface g ⊆ U ∧ ContMDiffOn 𝓘(ℝ,Space) (𝓡 2) ∞ r U ∧ (∀ x : surface g, r x.val=x) := by
  let D := Tube.framed g pole coords
  obtain ⟨U,op,inside,_,sm⟩ := Tube.framed_inverse_neighborhood g pole coords
  refine ⟨ambient ⁻¹' U,fun x => (D.chart.symm (ambient x)).1,op.preimage ambient_smooth.continuous,
    fun x hx => inside ⟨⟨x,hx⟩,rfl⟩,contMDiff_fst.comp_contMDiffOn (sm.comp ambient_smooth.contMDiffOn (fun _ h => h)),?_⟩
  intro x
  change (D.chart.symm (roundMap pole coords g x)).1 = x
  rw [←D.zero x,D.chart.left_inv (D.full ▸ mem_univ _)]

/-- For a continuous closed parametrized curve in an open region of the
surface a smooth representative and its entire homotopy lie in that region. -/
theorem smooth_in_open {V : Set (surface g)} (opV : IsOpen V)
    (f : C(Circle,surface g)) (inV : range f ⊆ V) :
    ∃ (k : C(Circle,surface g)) (_ : ContMDiff (𝓡 1) (𝓡 2) ∞ k),
      ∃ H : f.Homotopy k, ∀ t z, H (t,z) ∈ V := by
  obtain ⟨U,r,op,contains,sm,fix⟩ := smooth_retraction g
  let W := U ∩ r ⁻¹' V
  have opW : IsOpen W := sm.continuousOn.isOpen_inter_preimage op opV
  let u : C(Circle,Space) := (ContinuousMap.subtypeVal (surface g)).comp f
  have uw : range u ⊆ W := by
    rintro _ ⟨z,rfl⟩
    exact ⟨contains (f z).property, show r (f z).val ∈ V from by rw [fix]; exact inV (mem_range_self z)⟩
  obtain ⟨d,hd,thick⟩ := (isCompact_range u.continuous).exists_thickening_subset_open opW uw
  obtain ⟨v,close,_⟩ := u.continuous.exists_contMDiff_approx (I:=𝓡 1) ⊤ (continuous_const (y:=d)) (fun _ => hd)
  let lin : C(unitInterval × Circle,Space) :=
    ⟨fun p => (1-p.1.val) • u p.2+p.1.val • v p.2,by fun_prop⟩
  have line (p : unitInterval × Circle) : lin p ∈ W := by
    apply thick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨u p.2,mem_range_self _,?_⟩
    change (1-p.1.val) • u p.2+p.1.val • v p.2 ∈ Metric.ball (u p.2) d
    exact (convex_ball _ _ (Metric.mem_ball_self hd) (close p.2) (sub_nonneg.mpr p.1.property.2)
      p.1.property.1 (sub_add_cancel 1 _))
  have left (z : Circle) : lin (0,z)=u z := by simp [lin]
  have right (z : Circle) : lin (1,z)=v z := by simp [lin]
  have vU (z) : v z ∈ U := right z ▸ (line (1,z)).1
  have ks : ContMDiff (𝓡 1) (𝓡 2) ∞ (fun z => r (v z)) :=
    contMDiffOn_univ.mp (sm.comp v.contMDiff.contMDiffOn (fun z _ => vU z))
  let k : C(Circle,surface g) := ⟨_,ks.continuous⟩
  let H : f.Homotopy k := {
    toFun := fun p => r (lin p)
    continuous_toFun := sm.continuousOn.comp_continuous lin.continuous (fun p => (line p).1)
    map_zero_left := fun z => (congrArg r (left z)).trans (fix (f z))
    map_one_left := fun z => congrArg r (right z) }
  exact ⟨k,ks,H,fun t z => (line (t,z)).2⟩

/-- Each particular vertical rim has a smooth representative freely
homotopic to its signed physical core within its own open cylinder. -/
theorem vertical {g : ℕ} (hg : 0<g) (i : CircuitIndex.Color g) (angle : Circle ≃ₜ BoundaryCircles.Clock) :
    ∃ (k : C(Circle,surface g)) (_ : ContMDiff (𝓡 1) (𝓡 2) ∞ k),
      ∃ H : (VerticalSourceCore.coreCircle hg i angle).Homotopy k,
        ∀ t z, H (t,z) ∈ range (VerticalTopologicalBlock.cylinder hg i angle) := by
  apply smooth_in_open g (VerticalTopologicalBlock.cylinder_open hg i angle).isOpen_range
  rintro _ ⟨z,rfl⟩
  exact ⟨(z,0),rfl⟩

end EmbeddedSurfaces.Geometry.Seed.SmoothCoreMap
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothCoreMap.vertical
