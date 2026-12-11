import SurfaceConcordance.ImageAction

/-! Theorem (1) of Heil (1981), p. 147, in the nonseparating smooth
closed case. The bundle alternative and homotopy exactness are separate.
Neither input mentions a square root or an exceptional coset. -/
noncomputable section
namespace SurfaceConcordance
open Manifold Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


section
variable {S P : Type*} [TopologicalSpace S] [TopologicalSpace P]

/-- Locally a product over the base. The distinguished fibre is exactly the
given image. No choice of monodromy or identification of the kernel. -/
def Geometric.CircleFibre (f : C(S,P)) (p : C(P,AddCircle (1 : ℝ))) (v : S) : Prop :=
  (range f = p ⁻¹' {p (f v)}) ∧
  ∀ y, ∃ U : Set (AddCircle (1 : ℝ)), IsOpen U ∧ y ∈ U ∧
    ∃ e : ↥(p ⁻¹' U) ≃ₜ (↥U × S), ∀ x, (e x).1.val = p x.val

/-- Homotopy exact sequence of a locally trivial bundle over the circle,
using π₁(S¹) ≃ ℤ and an arbitrary whisker. -/
axiom External.circle_fibre_kernel [PathConnectedSpace S] [PathConnectedSpace P]
    (f : C(S,P)) (embedded : IsEmbedding f) (p : C(P,AddCircle (1 : ℝ)))
    (v : S) (bundle : CircleFibre f p v) {z : P} (a : Path z (f v)) :
    ∃ χ : FundamentalGroup P z →* Multiplicative ℤ, χ.ker = surfaceImage f v a

end
end SurfaceConcordance
