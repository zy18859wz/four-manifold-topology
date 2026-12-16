module

public import Brunnian.Appendix.Seifert
public import Brunnian.Appendix.Complement
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.Complex.Basic

/-!
# Scalar regular values and oriented level sets

The two classical inputs are independent of links. References are
to Lee, Introduction to Smooth Manifolds, second edition. The relative
transversality statement is derived from the scalar Sard input below.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

/-- The dense regular values consequence of Sard's theorem, Lee 6.10,
for scalar functions on open subsets of round spheres. -/
def ScalarSard : Prop :=
  ∀ {d : ℕ} (U : Set (S d)), IsOpen U → ∀ f : S d → ℝ,
    (∀ x ∈ U, ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ f x) →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t| < ε ∧
      ∀ x ∈ U, f x = t → Surjective (mvfderiv (𝓡 d) f x)

/-- A smooth oriented model for the zero level, with its inclusion.
The tangent condition says every vector in the kernel is tangent to
the level. The other inclusion follows by differentiating the constant
restriction. -/
structure LevelModel (n : ℕ) (g : S (n+2) → ℝ) where
  M : Type
  [topology : TopologicalSpace M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  [charts : ChartedSpace (E (n+1)) M]
  [manifold : IsManifold (𝓡 (n+1)) ∞ M]
  orientable : Orientable (n+1) M
  incl : M → S (n+2)
  embedded : IsSmoothEmbedding (𝓡 (n+1)) (𝓡 (n+2)) ∞ incl
  image : range incl = {x | g x = 0}
  tangent : ∀ p v, mvfderiv (𝓡 (n+2)) g (incl p) v = 0 →
    ∃ w, mfderiv (𝓡 (n+1)) (𝓡 (n+2)) incl p w = v

/-- A regular scalar level on an oriented round sphere. Lee Corollary
5.14 gives the embedded submanifold, Proposition 5.38 the tangent
kernel and Propositions 15.23 and 15.6 the oriented atlas. -/
def OrientedRegularLevel : Prop :=
  ∀ {n : ℕ} (g : S (n+2) → ℝ), ContMDiff (𝓡 (n+2)) 𝓘(ℝ,ℝ) ∞ g →
    (∀ x, g x = 0 → Surjective (mvfderiv (𝓡 (n+2)) g x)) → Nonempty (LevelModel n g)

def TransverseAt {d : ℕ} (F : S d → ℂ) (x : S d) : Prop :=
  ContMDiffAt (𝓡 d) 𝓘(ℝ,ℂ) ∞ F x ∧
    ((F x).im = 0 → Surjective (mvfderiv (𝓡 d) (fun y => (F y).im) x))

/-- The relative approximation statement for the real axis, including
agreement on a neighbourhood of the prescribed compact set. -/
def RelativeTransversality : Prop :=
  ∀ {d : ℕ} (F : C(S d,ℂ)) (K : Set (S d)), IsCompact K →
    (∀ x ∈ K, ∀ᶠ y in 𝓝 x, TransverseAt F y) →
    ∀ ε : ℝ, 0 < ε → ∃ G : S d → ℂ, (∀ x, TransverseAt G x) ∧
      (∀ x, dist (G x) (F x) < ε) ∧ ∀ x ∈ K, G =ᶠ[𝓝 x] F

end Brunnian.Level
