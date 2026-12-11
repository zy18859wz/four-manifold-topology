import SurfaceConcordance.InsertDiskChart
import SurfaceConcordance.InsertPatchCount

/-! Standard changes of model and relative transversality. The underlying
manifolds, relative regions and graph control are explicit. -/
noncomputable section
namespace SurfaceConcordance.External
open Geometric Sphere Set Topology Filter
open scoped Manifold ContDiff

/-- The 3-sphere as the quotient of a cube and in stereographic coordinates. -/
axiom round_model : ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace (Euc 3) T)
    (_ : IsManifold (𝓡 3) ∞ T) (_ : T2Space T) (_ : CompactSpace T)
    (_ : SecondCountableTopology T) (_ : SimplyConnectedSpace T)
    (c : Sphere.Chart T), SmoothChart c

/-- Cubical homotopy groups are functorial under change of basepoint.
This is the dimension-three moving-boundary version. -/
axiom transport_three {X : Type*} [TopologicalSpace X] {x y : X} (ν : Path x y) :
    ∃ e : PiThree X x ≃ PiThree X y, ∀ (α : PiThree X x) (b : GenLoop (Fin 3) X y),
      e α = Additive.ofMul ⟦b⟧ ↔
        ∃ a : GenLoop (Fin 3) X x, Additive.ofMul ⟦a⟧ = α ∧ movingBoundary ν a b

/-- Smale–Hirsch for a parallelizable three-sphere into a five-manifold,
followed by ordinary relative multijet general position. -/
axiom immersed_representative {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    [IsManifold (𝓡 3) ∞ T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [SimplyConnectedSpace T] (c : Sphere.Chart T) (sc : SmoothChart c)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology X] (y : X × I) (hy : 0 < y.2 ∧ y.2 < 1)
    (β : PiThree X y.1) :
    ∃ b : C(T,X × I), ∃ hb : b c.pole = y,
      atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) = β ∧ Ordinary b ∧
      (∀ z, b z = y → z = c.pole) ∧ CompactSpace (OrderedDouble b) ∧ Finite (Raw b)

/-- Relative smooth approximation and two-point transversality, with a
compact fixed region lying in a smooth coordinate domain. At a fixed pair
the normal-surjectivity test is in the coordinates of that domain. -/
axiom fixed_chart_pair {m n : ℕ} {S X T : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
    [ChartedSpace (Euc m) S] [ChartedSpace (Euc n) X] [ChartedSpace (Euc (m+1)) T]
    [IsManifold (𝓡 m) ∞ S] [IsManifold (𝓡 n) ∞ X] [IsManifold (𝓡 (m+1)) ∞ T]
    [T2Space S] [T2Space X] [T2Space T] [CompactSpace S]
    [SecondCountableTopology S] [SecondCountableTopology X] [SecondCountableTopology T]
    (a : C(S × I,X × I)) (f : C(S,X)) (fi : Function.Injective f)
    (sf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (bot : ∀ᶠ t in 𝓝 (0:I), ∀ s, a (s,t) = (f s,t))
    (top : ∀ᶠ t in 𝓝 (1:I), ∀ s, a (s,t) = (f s,t))
    (int : ∀ u, 0 < u.2 → u.2 < 1 → 0 < (a u).2 ∧ (a u).2 < 1)
    (j : OpenPartialHomeomorph (S × I) T) (K : Set (S × I))
    (sm : ContMDiffOn (cyl m) (𝓡 (m+1)) ∞ j j.source)
    (si : ContMDiffOn (𝓡 (m+1)) (cyl m) ∞ j.symm j.target)
    (closed : IsClosed K) (sub : K ⊆ j.source)
    (b : C(T,X × I)) (smooth : ContMDiff (𝓡 (m+1)) (cyl n) ∞ b)
    (inside : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)
    (reg : ∀ z : OrderedDouble b, NormalSurjective ((𝓡 (m+1)).prod (𝓡 (m+1))) (cyl n)
      (b ∘ Prod.fst) (b ∘ Prod.snd) z.val)
    (agree : ∀ u ∈ j.source, a u = b (j u))
    (W : Set ((S × I) × X × I)) (op : IsOpen W) (ctrl : ∀ z, (z,a z) ∈ W) :
    ∃ B : C(S × I,X × I), Set.EqOn B a K ∧ (∀ z, (z,B z) ∈ W) ∧
      (∀ᶠ t in 𝓝 (0:I), ∀ s, B (s,t) = (f s,t)) ∧
      (∀ᶠ t in 𝓝 (1:I), ∀ s, B (s,t) = (f s,t)) ∧
      (∀ u, 0 < u.2 → u.2 < 1 → 0 < (B u).2 ∧ (B u).2 < 1) ∧
      ContMDiff (cyl m) (cyl n) ∞ B ∧
      ∀ z : OrderedDouble B, NormalSurjective ((cyl m).prod (cyl m)) (cyl n)
        (B ∘ Prod.fst) (B ∘ Prod.snd) z.val

end SurfaceConcordance.External
