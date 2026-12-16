module

public import Brunnian.Geometry.Smooth
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Euclidean models, interiors and orientations

A chart is a diffeomorphism between relatively open parts of two subsets.
The model for a four-manifold with boundary is the coordinate half-space.
A connected piece has a point to make base change in π₁ visible. No map is
required to fix these points.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology

/-- The coordinate subspace on the first n axes. -/
def plane (n : ℕ) : Region := {x | ∀ j : Fin 10, n ≤ j.val → x j = 0}
def half (n : ℕ) : Region := {x ∈ plane n | 0 ≤ x 0}

def squareSum (a b : ℕ) (x : V) : ℝ :=
  ∑ j : Fin 10, if a ≤ j.val ∧ j.val < b then x j ^ 2 else 0

def disk (n : ℕ) : Region := {x ∈ plane n | squareSum 0 n x ≤ 1}
def sphere (n : ℕ) : Region := {x ∈ plane (n+1) | squareSum 0 (n+1) x = 1}

/-- Circle times a closed three-ball. -/
def handle : Region := {x ∈ plane 5 | squareSum 0 2 x = 1 ∧ squareSum 2 5 x ≤ 1}
/-- Circle times Euclidean three-space. -/
def cylinder : Region := {x ∈ plane 5 | squareSum 0 2 x = 1}
/-- The common boundary of the two pieces of the product decomposition. -/
def seam : Region := {x ∈ plane 5 | squareSum 0 2 x = 1 ∧ squareSum 2 5 x = 1}
/-- The other piece, a closed two-disk times a two-sphere. -/
def cap : Region := {x ∈ plane 5 | squareSum 0 2 x ≤ 1 ∧ squareSum 2 5 x = 1}
/-- The zero-section of the sphere tube in cap coordinates. -/
def belt : Region := {x ∈ cap | x 0 = 0 ∧ x 1 = 0}
def product13 : Region := {x ∈ plane 6 | squareSum 0 2 x = 1 ∧ squareSum 2 6 x = 1}

/-- A point of X has a chart into a relatively open piece of P. -/
def ModeledAt (X P : Region) (x : V) : Prop :=
  ∃ U W : Region, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ Diffeomorphic (X ∩ U) (P ∩ W)

/-- Smooth submanifold, with boundary allowed. -/
def ManifoldDim (n : ℕ) (X : Region) : Prop :=
  1 ≤ n ∧ n ≤ 10 ∧ ∀ x ∈ X, ModeledAt X (half n) x

/-- Intrinsic interior, taken in dimension n. -/
def inside (n : ℕ) (X : Region) : Region := {x ∈ X | ModeledAt X (plane n) x}
def edge (n : ℕ) (X : Region) : Region := X \ inside n X
abbrev int4 := inside 4
abbrev bd4 := edge 4

theorem inside_subset {n : ℕ} {X : Region} : inside n X ⊆ X := fun _ h => h.1
theorem edge_subset {n : ℕ} {X : Region} : edge n X ⊆ X := fun _ h => h.1

theorem inside_union_edge (n : ℕ) (X : Region) : inside n X ∪ edge n X = X :=
  by
    ext x
    change (x ∈ inside n X ∨ x ∈ X ∧ x ∉ inside n X) ↔ x ∈ X
    by_cases h : x ∈ inside n X
    · exact iff_of_true (Or.inl h) (inside_subset h)
    · simp only [h, not_false_eq_true, and_true, false_or]

/-- A tangent vector in the interior, expressed by the velocity of a curve. -/
def Velocity (X : Region) (x v : V) : Prop :=
  ∃ γ : ℝ → V, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X

/-- A continuous field of ambient alternating forms, nonzero on each tangent
four-plane of the interior. This induces an orientation up to the boundary. -/
structure Orientation (X : Region) where
  volume : V → AlternatingMap ℝ V ℝ (Fin 4)
  continuous : ∀ v : Fin 4 → V, ContinuousOn (fun x => volume x v) (int4 X)
  nonzero : ∀ x ∈ int4 X, ∃ v : Fin 4 → V, (∀ i, Velocity X x (v i)) ∧ volume x v ≠ 0

def Orientable (X : Region) : Prop := Nonempty (Orientation X)

/-- A pointed, path connected manifold in the embedded model. -/
structure Body (n : ℕ) where
  pts : Region
  base : pts
  [pc : PathConnectedSpace pts]
  manifold : ManifoldDim n pts

attribute [instance] Body.pc
abbrev Four := Body 4

def Body.Compact {n : ℕ} (X : Body n) : Prop := IsCompact X.pts
def Body.Closed {n : ℕ} (X : Body n) : Prop := X.Compact ∧ edge n X.pts = ∅

/-- Interior connected sum, with the two punctured pieces displayed in the
result and boundary spheres identified by the product coordinates. In the
unoriented version the two ball parametrizations can absorb a reflection. -/
structure SumDiagram (X Y Z : Region) where
  leftBall : V → V
  rightBall : V → V
  left : V → V
  right : V → V
  first : IsEmb leftBall (disk 4) (int4 X)
  second : IsEmb rightBall (disk 4) (int4 Y)
  inl : IsEmb left (X \ leftBall '' inside 4 (disk 4)) Z
  inr : IsEmb right (Y \ rightBall '' inside 4 (disk 4)) Z
  cover : left '' (X \ leftBall '' inside 4 (disk 4)) ∪
    right '' (Y \ rightBall '' inside 4 (disk 4)) = Z
  overlap : ∀ x ∈ X \ leftBall '' inside 4 (disk 4), ∀ y ∈ Y \ rightBall '' inside 4 (disk 4),
    left x = right y ↔ ∃ p ∈ sphere 3, leftBall p = x ∧ rightBall p = y

def IsSum (X Y Z : Region) : Prop := Nonempty (SumDiagram X Y Z)

/-- Iterated connected sum of r copies of S¹ × S³ and a base manifold N. -/
def WithHandles : ℕ → Region → Region → Prop
  | 0, N, X => Diffeomorphic N X
  | r+1, N, X => ∃ Y : Four, Y.Closed ∧ WithHandles r N Y.pts ∧ IsSum product13 Y.pts X

def IsJ (r : ℕ) (X : Four) : Prop := X.Closed ∧ WithHandles r (sphere 4) X.pts

end Brunnian
