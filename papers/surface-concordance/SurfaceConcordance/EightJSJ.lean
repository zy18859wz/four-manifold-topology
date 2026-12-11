import SurfaceConcordance.EightJSJParallel

/-! Proposition 5.2 for the fixed quotient N. No geometric hypotheses
are supplied by a caller. IsJSJ quantifies over arbitrary finite cutting
systems. The slope count is a minimum over free homotopy classes. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def ActualRegions {X J : Type} [TopologicalSpace X] (P K : Set X) (t : J → C(Tor,X)) : Prop :=
  CutOpen t (reglue P K)

def exceptional : Set innerSpin.Base :=
  innerSpin.π '' {x | ∃ a : Cycle, a ≠ 0 ∧ innerSpin.act (a,x) = x}

theorem exceptional_iff (x : ↥other) : innerSpin.π x ∈ exceptional ↔ special x := by
  constructor
  · rintro ⟨y,⟨a,ne,e⟩,eq⟩
    obtain ⟨t,rfl⟩ := (innerSpin.orbits _ _).mp eq
    obtain ⟨_,i,u,rfl⟩ := ((inner_stabilizer y a).mp e).resolve_left ne
    exact ⟨i,t+u,innerSpin.add _ _ _⟩
  · intro h
    exact ⟨x,⟨Band.half,Band.half_ne_zero,(inner_stabilizer _ _).mpr (.inr ⟨rfl,h⟩)⟩,rfl⟩

theorem exactly_four : exceptional.ncard = 4 := by
  let p : Bool × Bool → innerSpin.Base := innerSpin.π ∘ singular
  have eq : exceptional = range p := by
    ext y
    obtain ⟨x,rfl⟩ := innerSpin.onto y
    rw [exceptional_iff]
    exact ⟨fun ⟨i,t,e⟩ => ⟨i,(innerSpin.orbits _ _).mpr ⟨t,e⟩⟩,
      fun ⟨i,h⟩ => ⟨i,(innerSpin.orbits _ _).mp h⟩⟩
  have inj : Function.Injective p := by
    intro i j e
    obtain ⟨t,h⟩ := (innerSpin.orbits _ _).mp e
    exact singular_separated i j t 0 (h.trans (innerSpin.zero _).symm)
  rw [eq,ncard_range_of_injective inj]
  simp

theorem fiber_index (x : ↥other) :
    FiberAt innerSpin.orbitRel x (if innerSpin.π x ∈ exceptional then 2 else 1) := by
  simpa only [exceptional_iff] using inner_multiplicity x

/-- The graph double, its two named torus classes, the minimal cutting
system, the two connected Seifert pieces, their actual orbit spaces,
and distance one in the common coordinates. -/
theorem proposition_5_2 :
    CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N ∧ ClosedOriented 3 N ∧
    HasContractibleCover N ∧
    (∀ (x : N) (γ : FundamentalGroup N x) (k : ℕ), 0 < k → γ ^ k = 1 → γ = 1) ∧
    HasCircleSplitting N ∧ IsJSJ cut ∧ (∀ i, IsPathConnected (range (cut i))ᶜ) ∧
    (Pairwise (fun i j => Disjoint (range (parallel i)) (range (parallel j))) ∧
      ∀ i, IsClosedEmbedding (parallel i) ∧ (∀ z,parallel i (0,z) = cut i z) ∧
        range (fun z : Tor => parallel i (1,z)) = manuscriptTorus i) ∧
    TwoRegions (range piece) other cut ∧ ActualRegions (range piece) other cut ∧
    TwicePunctured ↥outside 1 ∧ SmoothProduct ↥(range piece) ↥outside (Subtype.val ⁻¹' other) ∧
    Seifert outerSpin.orbitRel ∧ Nonempty (↥outside ≃ₜ outerSpin.Base) ∧
    (∀ x, FiberAt outerSpin.orbitRel x 1) ∧
    OrientedBody ↥other (Subtype.val ⁻¹' range piece) ∧ Seifert innerSpin.orbitRel ∧
    Nonempty (innerSpin.Base ≃ₜ Ann) ∧ exceptional.ncard = 4 ∧
    (∀ x, FiberAt innerSpin.orbitRel x (if innerSpin.π x ∈ exceptional then 2 else 1)) ∧
    CoordinateFibers cut outerSpin.orbitRel innerSpin.orbitRel ∧
    (∀ i x u a, (outerSpin.act (a,onOuter i (x,u))).val = cut i (x,u+a)) ∧
    (∀ i x u a, (innerSpin.act (a,onInner i (x,u))).val = cut i (x+a,u)) ∧
    (∀ i x u y v, IsLeast (meetingCounts i x u y v) 1) :=
  ⟨inferInstance,inferInstance,inferInstance,double_oriented,double_aspherical,
   double_torsion_free,circle_splitting,jsj,cut_nonseparating,parallel_tori,two_regions,
   cut_open two_regions,outside_genus,smooth_product,outer_seifert,outer_base,outer_regular,
   bodies.2,inner_seifert,inner_annulus,exactly_four,fiber_index,coordinate_fibers,
   outer_slope,inner_slope,intersection_one⟩

end SurfaceConcordance.GraphBuild.Cut
