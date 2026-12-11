import SurfaceConcordance.InsertPinch

/-! A smooth chart on the punctured sphere with the parameter cube
used only for its topological quotient. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Geometric Topology Set
open scoped Manifold ContDiff
variable {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]

def SmoothChart (c : Chart T) : Prop :=
  ∃ j : OpenPartialHomeomorph (Euc 3) T, j.source = Set.univ ∧
    j.target = {c.pole}ᶜ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ j j.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ j.symm j.target

end SurfaceConcordance.Sphere
