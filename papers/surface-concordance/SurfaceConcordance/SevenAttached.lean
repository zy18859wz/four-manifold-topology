import SurfaceConcordance.SevenNeat
import SurfaceConcordance.SevenAnnRim
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic
open Klein (Ann Mobius)
open Filter
variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PathConnectedSpace S] [SecondCountableTopology S] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
    {f : C(S,N)} {Z : Set N}

/-- Apply the rectification to the actual piecewise attached maps,
after moving the whole diagram by the ambient surface straightening. -/
theorem attached_neat
    (h : N ≃ₜ N) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ((homeoMap h).comp f))
    (s : S) (t : FundamentalGroup N (h (f s))) (c : C(Cycle,S)) (j : C(Cycle × Width,S))
    (reg : ∀ a σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z : Plane, z.2 ∈ thin →
      RegularAt 2 (fun y : Plane => j (ang (y.1+a),clipW (σ*y.2))) z)
    (D : C(Flat,Q)) (hd : IsClosedEmbedding D) {a : C(Ann,Q)}
    (zero : ∀ z, D (z,zeroW) = a z)
    (start : ∀ u w, D ((0,u),w) = topAnn (crossW w,u))
    (meet : ∀ z w, includeQ (D (z,w)) ∈ range f ↔ z.1 = 1)
    (over : ∀ u w, f (j (u,w)) = includeQ (D ((1,u),w)))
    (off : Disjoint (range includeV) (range f))
    (n : ℤ) (u : C(Mobius,N)) (eu : IsClosedEmbedding u)
    (old : ∀ x, u (shrink x) = includedBand n x)
    (add : ∀ z, u (outer z) = includeQ (a z))
    (edge : ∀ v, u (Klein.rim v) = f (c v)) (cut : u ⁻¹' range f = range Klein.rim)
    (hz : IsClosed Z) (dis : Disjoint ((h ∘ parametrization u) '' strip) Z)
    (core : basedCore (h ∘ parametrization u) ((homeoMap h).comp f) s t) :
    let F := (homeoMap h).comp f
    ∃ b : Cylinder → N, NeatBand b (range F) ∧ Disjoint (b '' strip) Z ∧
      b '' strip ∩ range F = range (F.comp c) ∧ basedCore b F s t ∧
      (∀ v, b (v,1) = F (c v)) := by
  obtain ⟨L,el,m,o⟩ := join_box D hd start n
  have mem (x) : h x ∈ range ((homeoMap h).comp f) ↔ x ∈ range f := by
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,h.injective hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl⟩
  refine neat_of_block ef s t c j reg ((homeoMap h).comp L) (h.isClosedEmbedding.comp el)
    (fun v w => congrArg h ((o _).trans (over v w).symm))
    (fun x => (mem _).trans (box_face D n off meet L m o x))
    ((homeoMap h).comp u) (fun p => congrArg h (box_axis D n zero u old add L m o p))
    (h.isClosedEmbedding.comp eu) (fun v => congrArg h (edge v)) ?_ hz dis core
  rw [← cut]
  exact Set.ext fun p => mem (u p)

end GraphBuild.Cyclic
end SurfaceConcordance
