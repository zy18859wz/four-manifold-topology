import SurfaceConcordance.GraphBuildDouble
import SurfaceConcordance.CohomDuality
import SurfaceConcordance.SmoothInterior
import SurfaceConcordance.RaisedWinding

/-! Smooth structures and the underlying pairs used in the attachment.
No structure here contains an inclusion theorem, a surface, a band or an obstruction. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ClosedOriented (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  SecondCountableTopology X ∧ ∃ ch : ChartedSpace (Euc n) X,
    letI := ch
    IsManifold (𝓡 n) ∞ X ∧ Nonempty (OrientedAtlas n X)

def OrientedBody (X : Type) [TopologicalSpace X] (B : Set X) : Prop :=
  SecondCountableTopology X ∧ ∃ ch : ChartedSpace (EuclideanHalfSpace 3) X,
    letI := ch
    ∃ sm : IsManifold (𝓡∂ 3) ∞ X,
      letI := sm
      (𝓡∂ 3).boundary X = B ∧
      letI := SmoothInterior.euclidean (𝓡∂ 3) X
      Nonempty (OrientedAtlas 3 (SmoothInterior.space (𝓡∂ 3) X))

def fourSides : Set (I × I) :=
  {x | x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1}

def annulusEnds : Set Ann := {x | x.1 = 0 ∨ x.1 = 1}

end SurfaceConcordance.GraphBuild
namespace SurfaceConcordance.External
open Geometric GraphBuild Topology Set
open scoped Manifold ContDiff

/-- The standard oriented torus and its first homology. -/
axiom torus_surface :
    ClosedOriented 2 (Cycle × Cycle) ∧ ∀ z : Cycle × Cycle, HasSurfaceGenus z 1

/-- Classification of compact surfaces. Doubling a one-disk complement
of an orientable genus-g surface gives an orientable surface of genus 2g.
The two copies of the punctured surface are identified on the actual rim. -/
axiom surface_disk_double {X T R : Type} [TopologicalSpace X] [TopologicalSpace T]
    [TopologicalSpace R] [T2Space X] [T2Space T] [T2Space R]
    [CompactSpace X] [CompactSpace T] [CompactSpace R] [ConnectedSpace X]
    (smooth : ClosedOriented 2 X) (g : ℕ) (genus : ∀ x : X, HasSurfaceGenus x g)
    (d : C(I × I,X)) (disk : IsEmbedding d) (j : C(T,X)) (inc : IsEmbedding j)
    (a : C(R,T)) (inj : Function.Injective a)
    (punctured : range j = (d '' fourSidesᶜ)ᶜ)
    (rim : range (j.comp a) = d '' fourSides) :
    let D : Seam R T T := ⟨a,a,inj,inj⟩
    ClosedOriented 2 D.Space ∧ ∀ z : D.Space, HasSurfaceGenus z (2*g)

/-- Brouwer invariance of the interior, applied to a compact annulus. -/
axiom annulus_interior {S : Type} [TopologicalSpace S] [T2Space S]
    (chart : Nonempty (ChartedSpace (Euc 2) S))
    (f : C(Klein.Ann,S)) (inj : Function.Injective f) :
    interior (range f) = f '' annulusEndsᶜ

/-- Closed oriented surface times an interval, with the two endpoint faces. -/
axiom oriented_cylinder {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (s : ClosedOriented 2 S) :
    OrientedBody (S × I) (univ ×ˢ ({0,1} : Set I))

/-- A quotient of the slab by orientation-preserving affine chart changes.
Only local deck germs are needed, with matrices of positive determinant. -/
axiom oriented_slab {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (p : (I × ℝ) × ℝ → X) (cov : IsCoveringMap p) (onto : Function.Surjective p)
    (change : ∀ x y, p x = p y → ∃ a b : ℝ, ∃ σ : ℝ, 0 < σ * σ ∧
      ∃ h : (I × ℝ) × ℝ → (I × ℝ) × ℝ, h x = y ∧
      (∀ z, p (h z) = p z) ∧
      ∀ z, ((h z).1.1:ℝ) = σ*((z.1.1:ℝ)-1/2)+1/2 ∧
        (h z).1.2 = a+σ*z.1.2 ∧ (h z).2 = z.2+b) :
    OrientedBody X (p '' {z | z.1.1 = 0 ∨ z.1.1 = 1})

/-- Gluing alongArc a connected compact subsurface of one boundary component
on each side, in dimension three. The orientations may be chosen separately.
S and T parametrize the two incident boundary components. -/
axiom attach_surfaces {A X Y S T : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace T]
    [T2Space X] [T2Space Y] [T2Space S] [T2Space T] [T2Space A]
    [CompactSpace X] [CompactSpace Y] [CompactSpace S] [CompactSpace T] [CompactSpace A]
    [ConnectedSpace A] [ConnectedSpace S] [ConnectedSpace T]
    (s : ClosedOriented 2 S) (t : ClosedOriented 2 T)
    (surface : Nonempty (ChartedSpace (EuclideanHalfSpace 2) A))
    (i : C(S,X)) (j : C(T,Y)) (hi : Function.Injective i) (hj : Function.Injective j)
    (U : Set X) (F : Set Y) (u : IsClosed U) (f : IsClosed F)
    (du : Disjoint U (range i)) (df : Disjoint F (range j))
    (x : OrientedBody X (U ∪ range i)) (y : OrientedBody Y (F ∪ range j))
    (l : C(A,S)) (r : C(A,T)) (il : Function.Injective l) (ir : Function.Injective r) :
    let D : Seam A X Y := ⟨i.comp l,j.comp r,hi.comp il,hj.comp ir⟩
    OrientedBody D.Space
      ((D.L '' U ∪ D.L '' (i '' (interior (range l))ᶜ)) ∪
       (D.R '' F ∪ D.R '' (j '' (interior (range r))ᶜ)))

/-- Doubling any oriented smooth three-manifold alongArc its entire boundary. -/
axiom smooth_double {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
    [T2Space X] [T2Space A] [CompactSpace X] [CompactSpace A] (j : C(A,X))
    (inj : Function.Injective j) (o : OrientedBody X (range j)) :
    let D : Seam A X X := ⟨j,j,inj,inj⟩
    ClosedOriented 3 D.Space

/-- Compact cylinder over a circle, with its ordinary charts up to both rims. -/
axiom annulus_chart : Nonempty (ChartedSpace (EuclideanHalfSpace 2) Klein.Ann)

end SurfaceConcordance.External
