import EmbeddedSurfaces.Geometry.NormalCollarSection

/-! Smoothness of the actual inverse of a rotated product normal chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000
open Set Topology Manifold
open scoped ContDiff Manifold
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.ProductTube
open OAI.AlgebraicTopology.VanKampen RimIncidence
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
  (D : ProductTube f) (u : C(S,Circle))

theorem reframe_target : (D.reframe u).chart.target = D.chart.target := by
  simp [reframe]

/-- In the original tube coordinates the inverse rotates the normal vector
by the reciprocal of the gauge at its own footpoint. -/
theorem reframe_inverse_formula (y : X) :
    (D.reframe u).chart.symm y =
      ((D.chart.symm y).1, ((u (D.chart.symm y).1)⁻¹ : Circle).val * (D.chart.symm y).2) := rfl

theorem reframe_inverse_smooth {n m : ℕ} [ChartedSpace (Euclid n) S] [ChartedSpace (Euclid m) X]
    (hD : ContMDiffOn (𝓡 m) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ,ℂ) ∞ (fun x => (u x : ℂ))) :
    ContMDiffOn (𝓡 m) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (D.reframe u).chart.symm (D.reframe u).chart.target := by
  rw [D.reframe_target]
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ,ℂ) ∞ (fun x => ((u x)⁻¹ : Circle).val) := by
    simpa only [Function.comp_def,Complex.conjCLE_apply,Circle.coe_inv_eq_conj] using Complex.conjCLE.contDiff.contMDiff.comp hu
  have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1*z.2) := contDiff_fst.mul contDiff_snd
  let inv := fun z : S × ℂ => (z.1,((u z.1)⁻¹ : Circle).val * z.2)
  have hi : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ inv :=
    contMDiff_fst.prodMk (hm.contMDiff.comp ((hc.comp contMDiff_fst).prodMk_space contMDiff_snd))
  exact hi.comp_contMDiffOn hD

/-- At a fixed footpoint the moving normal phase keeps the original
oriented circle parametrization. The actual boundary homotopy gives the
basing path for identifying its winding-one class in the exterior group. -/
def reframe_fiber_homotopy (x : S) (a : Path (1 : Circle) (u x)) :
    (D.boundary.comp (Boundary.fiber x)).Homotopy ((D.reframe u).boundary.comp (Boundary.fiber x)) where
  toFun z := D.boundary (x,a z.1 * z.2)
  continuous_toFun := D.boundary.continuous.comp (continuous_const.prodMk ((a.continuous.comp continuous_fst).mul continuous_snd))
  map_zero_left z := by rw [a.source,one_mul]; rfl
  map_one_left z := by rw [a.target]; rfl

theorem reframe_positive_turn (x : S) (a : Path (1 : Circle) (u x)) :
    let H := D.reframe_fiber_homotopy u x a
    mapBasedLoops ((D.reframe u).boundary.comp (Boundary.fiber x)) (.mk (H.evalAt 1))
      ((winding 1).symm (.ofAdd 1)) = Boundary.meridian D.boundary x := by
  let H := D.reframe_fiber_homotopy u x a
  let w := (winding 1).symm (.ofAdd 1)
  let b := Path.Homotopic.Quotient.mk (H.evalAt 1)
  have h := Based.homotopy H 1 b w
  rw [show b ▷ b.symm = .refl _ by simp,Based.based_refl] at h
  exact h.symm

end EmbeddedSurfaces.Geometry.ProductTube
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_target
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_inverse_formula
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_inverse_smooth

#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_fiber_homotopy
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_positive_turn
