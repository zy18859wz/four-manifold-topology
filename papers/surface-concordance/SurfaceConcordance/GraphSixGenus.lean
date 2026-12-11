import SurfaceConcordance.GraphSixCover
import SurfaceConcordance.BlockGeometry

/-! Euler characteristic of finite coverings of closed oriented surfaces,
in the project's abelianization convention. See docs/CyclicVI.md. -/
noncomputable section
namespace SurfaceConcordance
open GraphBuild Set Topology

/-- Hatcher, Algebraic Topology, §2.2, Exercises 22 and 23, together with
Example 2.36 and Theorem 2A.1. The total space has the surface charts and
orientation pulled back through the covering. No embedding or realization
of a particular covering is asserted. -/
axiom External.orientable_surface_cover_rank {S E : Type}
    [TopologicalSpace S] [TopologicalSpace E] [T2Space S] [T2Space E]
    [CompactSpace S] [CompactSpace E] [PathConnectedSpace S] [PathConnectedSpace E]
    (oriented : ClosedOriented 2 S) (p : C(E,S)) (cov : IsCoveringMap p)
    (onto : Function.Surjective p) (d : ℕ) (degree : 0 < d)
    (fibers : ∀ s, Nonempty (Fin d ≃ ↥(p ⁻¹' {s})))
    (g : ℕ) (hg : 1 ≤ g) (z : E) (base : HasSurfaceGenus (p z) g) :
    HasSurfaceGenus z (d * (g - 1) + 1)

namespace GraphBuild.Cyclic

theorem genus_from_base (o : ClosedOriented 2 Surface) (gen : ∀ s : Surface, HasSurfaceGenus s 2)
    {d : ℕ} (hd : 0 < d) (x : ↥(sheets d)) : HasSurfaceGenus x (d+1) := by
  have : PathConnectedSpace ↥(sheets d) :=
    isPathConnected_iff_pathConnectedSpace.mp (sheets_connected hd)
  simpa using External.orientable_surface_cover_rank o (site d) (site_covering hd)
    (site_onto hd) d hd (fun s => ⟨site_fiber hd s⟩) 2 (by decide) x (gen (site d x))
end GraphBuild.Cyclic
end SurfaceConcordance
