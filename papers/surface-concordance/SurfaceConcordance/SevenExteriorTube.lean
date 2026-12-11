import SurfaceConcordance.SevenExteriorBundle
import SurfaceConcordance.GlueMotion
import Mathlib.Analysis.Normed.Module.Connected

/-! Closed tubular neighbourhoods. These data involve the embedding alone.
In particular there is no auxiliary surface and there are no homotopy-group conditions. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold Geometric Filter

abbrev Disk2 := ↥(Metric.closedBall (0 : Euc 2) 1)
abbrev Rim2 := ↥(Metric.sphere (0 : Euc 2) 1)
abbrev Outside {W : Type*} [TopologicalSpace W] (B : Set W) := (interior B)ᶜ

variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) W] (f : C(S,W))

/-- Consequences of an orthonormal trivialization over a coordinate ball
centred at s. The base ball is parametrized by the entire plane. The
normal coordinate is only used near f s, away from the rim. -/
structure Coordinates (B : Set W) (π : C(B,S))
    (out : C(↥(range f)ᶜ,Outside B)) (s : S) where
  base : W → Euc 2
  n : W → Euc 2
  base_reg : ∀ᶠ y in 𝓝 (f s), ContinuousAt base y
  smooth : ContMDiffAt (𝓡 4) (𝓡 2) ∞ n (f s)
  core : n ∘ f =ᶠ[𝓝 s] fun _ => 0
  submersion : Function.Surjective (mfderiv (𝓡 4) (𝓡 2) n (f s))
  rim : C(Euc 2 × Rim2,↥(Outside B ∩ B))
  at_center : ∀ v,π (sharedRight (Outside B) B (rim (0,v))) = s
  angle : C(↥((π.comp (sharedRight (Outside B) B)) ⁻¹' {s}),Rim2)
  angle_inverse : ∀ x,rim (0,angle x) = x.val
  radial : ∀ᶠ y in 𝓝 (f s),∀ (hy : y ∈ (range f)ᶜ) (v : Rim2) (a : ℝ),
    0 < a → n y = a • v.val → out ⟨y,hy⟩ = sharedLeft (Outside B) B (rim (base y,v))

/-- A closed normal disk bundle embedded in W. The sphere subbundle
is precisely the frontier, and the parametrized zero section is f.
The chosen radial retraction is defined on the complement of the core. -/
structure Tube where
  body : Set W
  closed : IsClosed body
  inside : range f ⊆ interior body
  seam : Bicollar (Outside body) body
  π : C(body,S)
  zero : ∀ x,π ⟨f x,interior_subset (inside (mem_range_self x))⟩ = x
  charts : ∀ s,∃ U : Set S,s ∈ U ∧ IsOpen U ∧
    ∃ e : ↥(π ⁻¹' U) ≃ₜ ↥U × Disk2,
      (∀ x,(e x).1.val = π x.val) ∧
      (∀ x,(e x).2.val = 0 ↔ x.val.val ∈ range f) ∧
      (∀ x,‖(e x).2.val‖ = 1 ↔ x.val.val ∈ Outside body)
  rims : LocallyTrivial (π.comp (sharedRight (Outside body) body)) Rim2
  out : C(↥(range f)ᶜ,Outside body)
  fixes : ∀ x,x.val ∈ Outside body → (out x).val = x.val
  coordinates : ∀ s,Nonempty (Coordinates f body π out s)

theorem Tube.disks (T : Tube f) : LocallyTrivial T.π Disk2 := by
  intro s
  obtain ⟨U,h,o,e,p,_⟩ := T.charts s
  exact ⟨U,h,o,e,p⟩

theorem disk_contract : ContractibleSpace Disk2 :=
  (convex_closedBall (0 : Euc 2) 1).contractibleSpace ⟨0,Metric.mem_closedBall_self (by norm_num)⟩

theorem rim_connected : PathConnectedSpace Rim2 := by
  have h : 1 < Module.rank ℝ (Euc 2) := by
    rw [← Module.finrank_eq_rank]
    simp [Geometric.Euc]
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 (by norm_num))

end SurfaceConcordance.Exterior
namespace SurfaceConcordance.External
open Set Topology Manifold Exterior Geometric
open scoped Manifold ContDiff

/-- Lee, Introduction to Riemannian Manifolds, second edition, Thm 5.25,
restricted to a smaller closed radius. See docs/ExteriorVII.md for the
bundle charts, collar, normal derivative, and radial formulas. -/
axiom closed_tubular_neighbourhood {S W : Type*}
    [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [TopologicalSpace W] [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    [T2Space W] [SecondCountableTopology W]
    (f : C(S,W)) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) : Nonempty (Tube f)

end SurfaceConcordance.External
