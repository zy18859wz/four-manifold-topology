import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

/-! The lifting step on p. 20. The first coordinate is the deformation
parameter. For a track use P = S × I, with boundary the two end levels. -/
namespace SurfaceConcordance

open unitInterval

theorem exists_real_height_rel {P : Type*} [TopologicalSpace P]
    (u : C(unitInterval × P, AddCircle (1 : ℝ))) (ends : Set P)
    (zero_start : ∀ x, u (0,x) = 0)
    (fixed : ∀ r x, x ∈ ends → u (r,x) = 0) :
    ∃ h : C(unitInterval × P, ℝ),
      (∀ z, (h z : AddCircle (1 : ℝ)) = u z) ∧
      (∀ x, h (0,x) = 0) ∧ (∀ r x, x ∈ ends → h (r,x) = 0) := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let z : C(P,ℝ) := .const _ 0
  have h₀ (x : P) : u (0,x) = (z x : AddCircle (1 : ℝ)) := by simpa [z] using zero_start x
  let h := cov.liftHomotopy u z h₀
  have lifts (y) : (h y : AddCircle (1 : ℝ)) = u y := congrFun (cov.liftHomotopy_lifts u z h₀) y
  refine ⟨h, lifts, cov.liftHomotopy_zero u z h₀, ?_⟩
  intro r x hx
  have cont : Continuous (fun s => h (s,x)) := h.continuous.comp (continuous_id.prodMk continuous_const)
  exact (cov.const_of_comp cont (fun a b => (lifts (a,x)).trans <|
    (fixed a x hx).trans ((fixed b x hx).symm.trans (lifts (b,x)).symm)) r 0).trans
      (cov.liftHomotopy_zero u z h₀ x)

end SurfaceConcordance
