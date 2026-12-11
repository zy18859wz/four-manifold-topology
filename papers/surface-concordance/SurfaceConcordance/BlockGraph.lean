import SurfaceConcordance.BlockCollar
import SurfaceConcordance.BlockWedge

/-! Two disjoint incompressible tori and the locally free circle
actions on the actual compact regions that they bound. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Cut
open Cyclic

theorem detect_cut (i : Bool) : readTorus.comp (cut i) = doubleAngle := by
  apply ContinuousMap.ext
  intro z
  refine Prod.ext ?_ (fiber_read (intoR (rimBase i z.1)) z.2)
  obtain ⟨t,e⟩ := piece_fold (rimBase i z.1,z.2)
  change longitudinalV (toV (fold (piece (rimBase i z.1,z.2)))) = z.1+z.1
  rw [e]
  rfl

theorem cut_pi (i : Bool) (z : Tor) : Function.Injective (FundamentalGroup.map (cut i) z) := by
  have inj : Function.Injective (FundamentalGroup.map (readTorus.comp (cut i)) z) := by
    rw [detect_cut]
    intro a b e
    apply CategoryTheory.End.ext
    exact double_cover.injective_path_homotopic_map z z (congrArg (fun u => u.asHom) e)
  intro a b e
  apply inj
  have formula (p : FundamentalGroup Tor z) :
      FundamentalGroup.map (readTorus.comp (cut i)) z p =
        FundamentalGroup.map readTorus ((cut i) z) (FundamentalGroup.map (cut i) z p) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  rw [formula,formula,e]


def straightforward : Spin (↥outside × Cycle) where
  act := ⟨fun z => (z.2.1,z.2.2+z.1),by fun_prop⟩
  zero z := by simp
  add a b z := by simp [add_comm a b,add_assoc]
  short a z h := .inl (add_eq_left.mp (congrArg (fun p : ↥outside × Cycle => p.2) h))

theorem product_spin : Nonempty (Spin ↥(range piece)) := by
  let f : C(↥outside × Cycle,↥(range piece)) :=
    ⟨fun x => ⟨piece x,mem_range_self x⟩,piece.continuous.subtype_mk _⟩
  have i : Function.Injective f := fun _ _ h => piece_closed.injective (congrArg Subtype.val h)
  have all (x : ↥(range piece)) : x ∈ range f ∨ x ∈ range f := by
    obtain ⟨z,e⟩ := x.property
    exact .inl ⟨z,Subtype.ext e⟩
  obtain ⟨w,_⟩ := fuse f f i i all straightforward straightforward (by
    intro a x y h
    rw [i h])
  exact ⟨w⟩
end Cut

open Cut Cyclic
/-- A sufficient geometric criterion for a graph manifold. The closed pieces
cover X and have exactly the displayed disjoint two-sided tori in common.
The collar images are embedded copies of the full compact product. -/
def HasCircleSplitting (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (P K : Set X) (t : Bool → C(Tor,X)) (b : Bool → C(I × Tor,X)),
    IsClosed P ∧ IsClosed K ∧ P ∪ K = univ ∧ P ∩ K = ⋃ i, range (t i) ∧
    Nonempty (Spin ↥P) ∧ Nonempty (Spin ↥K) ∧
    Pairwise (fun i j => Disjoint (range (t i)) (range (t j))) ∧
    ∀ i, IsClosedEmbedding (t i) ∧
      (∀ z, Function.Injective (FundamentalGroup.map (t i) z)) ∧
      IsClosedEmbedding (b i) ∧ (∀ z, b i (Concat.mid,z) = t i z) ∧
      (∀ r : I, ∀ z, r.val < 1/2 → b i (r,z) ∉ K) ∧
      (∀ r : I, ∀ z, 1/2 < r.val → b i (r,z) ∉ P)

theorem circle_splitting : HasCircleSplitting N := by
  refine ⟨_,other,cut,Cut.collar,(isCompact_range piece.continuous).isClosed,
    closed_other,whole,common,product_spin,other_spin,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact ne (cut_unique h.symm).1
  · intro i
    exact ⟨(cut i).continuous.isClosedEmbedding (fun _ _ e => (cut_unique e).2),
      cut_pi i,collar_closed i,collar_center i,collar_before i,collar_after i⟩

/-- This states the decomposition criterion directly. No minimality of
the cutting system or assertion about the smoothness of the seams. -/
theorem graph_double :
    CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N ∧ ClosedOriented 3 N ∧
    HasContractibleCover N ∧
    (∀ (x : N) (γ : FundamentalGroup N x) (k : ℕ), 0 < k → γ ^ k = 1 → γ = 1) ∧
    HasCircleSplitting N ∧ Function.LeftInverse fold duplicate.L :=
  ⟨inferInstance,inferInstance,inferInstance,double_oriented,double_aspherical,
    double_torsion_free,circle_splitting,fold_first⟩

end SurfaceConcordance.GraphBuild
