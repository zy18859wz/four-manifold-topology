module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Links of arbitrary sphere dimension

Components are unparametrized images of smooth embeddings into the round sphere.
The relation on links forgets their order. We also record when an isotopy can be
chosen to match a specified order. A closed disk is represented by restricting a
smooth embedding on an open neighborhood to the unit ball. One can use all of
Euclidean space for that neighborhood by radial reparametrization outside the ball.
-/

@[expose] public section

noncomputable section

namespace Brunnian.Appendix

open Set Manifold Metric
open scoped Manifold ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (n : ℕ) := ↥(sphere (0 : E (n + 1)) 1)

structure Link (n m : ℕ) where
  param : Fin m → S n → S (n + 2)
  embedded : ∀ i, IsSmoothEmbedding (𝓡 n) (𝓡 (n + 2)) ∞ (param i)
  disjoint : Pairwise fun i j => Disjoint (range (param i)) (range (param j))

variable {n m : ℕ}

/-- A smooth ambient isotopy, parameterized on the real line to give smoothness
at both endpoints. Only its restriction to the unit interval is used. -/
structure SmoothMotion (d : ℕ) where
  atTime : ℝ → S d ≃ₘ⟮𝓡 d, 𝓡 d⟯ S d
  start : ∀ x, atTime 0 x = x
  smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓡 d) ∞
    (fun z : ℝ × S d => atTime z.1 z.2)
  smooth_inv : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓡 d) ∞
    (fun z : ℝ × S d => (atTime z.1).symm z.2)

/-- Topological ambient isotopy, including joint continuity of the inverses. -/
structure TopologicalMotion (d : ℕ) where
  atTime : unitInterval → S d ≃ₜ S d
  start : ∀ x, atTime 0 x = x
  continuous : Continuous (fun z : unitInterval × S d => atTime z.1 z.2)
  continuous_inv : Continuous (fun z : unitInterval × S d => (atTime z.1).symm z.2)

namespace Link

def component (L : Link n m) (i : Fin m) := range (L.param i)

def support (L : Link n m) := ⋃ i, L.component i

abbrev Complement (L : Link n m) := ↥(L.supportᶜ)

def TopologicallyIsotopic (L U : Link n m) : Prop :=
  ∃ H : TopologicalMotion (n + 2), H.atTime 1 '' L.support = U.support

def SmoothlyIsotopic (L U : Link n m) : Prop :=
  ∃ H : SmoothMotion (n + 2), H.atTime 1 '' L.support = U.support

/-- Disjoint spanning disks in the sense of Komatsu. No choice of parametrization
of the boundary spheres is required to extend over those disks. -/
def IsUnlink (L : Link n m) : Prop :=
  ∃ f : Fin m → E (n + 1) → S (n + 2),
    (∀ i, IsSmoothEmbedding (𝓡 (n + 1)) (𝓡 (n + 2)) ∞ (f i)) ∧
    (Pairwise fun i j => Disjoint (f i '' closedBall 0 1) (f j '' closedBall 0 1)) ∧
    ∀ i, f i '' sphere 0 1 = L.component i

end Link

/-- The positive-codimension case of the finite disk theorem for a round sphere.
Kosiński, *Differential Manifolds*, III.3.7, and Hirsch, *Differential Topology*,
Ch. 8, Thm. 1.3. We exclude a one-dimensional target and require disjointness
only on the closed disks. -/
def FiniteDiskTheorem : Prop :=
  ∀ (k d r : ℕ), 2 ≤ d → k < d →
    ∀ (f g : Fin r → E k → S d),
    (∀ i, IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ (f i)) →
    (∀ i, IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ (g i)) →
    (Pairwise fun i j => Disjoint (f i '' closedBall 0 1) (f j '' closedBall 0 1)) →
    (Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1)) →
    ∃ H : SmoothMotion d, ∀ i, ∀ x ∈ closedBall (0 : E k) 1, H.atTime 1 (f i x) = g i x

namespace Link

variable {L U : Link n m}

/-- The resulting ambient isotopy can realize any specified matching of components. -/
theorem match_unlinks (disks : FiniteDiskTheorem)
    (hL : L.IsUnlink) (hU : U.IsUnlink) (σ : Equiv.Perm (Fin m)) :
    ∃ H : SmoothMotion (n + 2), ∀ i, H.atTime 1 '' L.component i = U.component (σ i) := by
  obtain ⟨f, hf, df, bf⟩ := hL
  obtain ⟨g, hg, dg, bg⟩ := hU
  obtain ⟨H, hH⟩ := disks (n + 1) (n + 2) m (by omega) (by omega)
    f (g ∘ σ) hf (fun i => hg (σ i)) df (fun _ _ h => dg (σ.injective.ne h))
  refine ⟨H, fun i => ?_⟩
  rw [← bf i, ← bg (σ i), image_image]
  exact image_congr fun x hx => hH i x (sphere_subset_closedBall hx)

theorem isotopy_of_unlinks (disks : FiniteDiskTheorem)
    (hL : L.IsUnlink) (hU : U.IsUnlink) : L.SmoothlyIsotopic U := by
  obtain ⟨H, hH⟩ := match_unlinks disks hL hU (Equiv.refl _)
  refine ⟨H, ?_⟩
  unfold support
  rw [image_iUnion]
  exact iUnion_congr hH

theorem empty_unlink (L : Link n 0) : L.IsUnlink :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end Link
end Brunnian.Appendix

