import SurfaceConcordance.InsertDiskChart

/-! Ordinary interior charts and Brouwer's invariance of domain.
The target is any finite-dimensional manifold, with corners allowed. -/
noncomputable section
namespace SurfaceConcordance.External
open Geometric Set Topology
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (J : ModelWithCorners ℝ E H)

/-- Category B. Interior coordinate balls form a basis, centered at the
chosen point, with the open ball reparametrized by Euclidean space. -/
axiom interior_coordinates [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]
    [SecondCountableTopology M] (n : ℕ) (dim : Module.finrank ℝ E = n) (x : M)
    (hx : J.IsInteriorPoint x) (O : Set M) (op : IsOpen O) (mem : x ∈ O) :
    ∃ j : OpenPartialHomeomorph (Euc n) M, j.source = univ ∧ j.target ⊆ O ∧
      j 0 = x ∧ ContMDiffOn (𝓡 n) J ∞ j j.source ∧ ContMDiffOn J (𝓡 n) ∞ j.symm j.target

/-- Category B. Invariance of domain in interior coordinates, restricted to the open cube. -/
axiom cell_interior_open [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]
    [SecondCountableTopology M] (n : ℕ) (dim : Module.finrank ℝ E = n)
    (e : C((Fin n → I),M)) (emb : IsEmbedding e) (int : ∀ z, J.IsInteriorPoint (e z)) :
    IsOpen (e '' (Cube.boundary (Fin n))ᶜ)

end SurfaceConcordance.External
