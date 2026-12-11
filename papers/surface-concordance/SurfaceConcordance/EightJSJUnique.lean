import SurfaceConcordance.EightPiece
import SurfaceConcordance.EightJSJMinimal

/-! Uniqueness up to ambient isotopy of both Seifert structures.
The boundary need not be fixed pointwise. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Topology Set Cyclic

/-- An ambient isotopy, starting at the identity and ending at a
homeomorphism taking exactly the fibers of r to the fibers of s. -/
def FiberIsotopy {X : Type} [TopologicalSpace X] (r s : Setoid X) : Prop :=
  ∃ H : I → X ≃ₜ X,
    Continuous (fun p : I × X => H p.1 p.2) ∧
    Continuous (fun p : I × X => (H p.1).symm p.2) ∧
    (∀ x, H 0 x = x) ∧ ∀ x y, r.r x y ↔ s.r (H 1 x) (H 1 y)

end SurfaceConcordance.GraphBuild.Cut
namespace SurfaceConcordance.External
open Topology Set GraphBuild GraphBuild.Cut GraphBuild.Cyclic

/-- Category B, AFW 1.5.2, boundary case. A pair of disjoint embedded
tori exhausting the boundary excludes the one-boundary exceptions.
The fundamental group of the remaining exception is abelian. -/
axiom afw_unique_fibration {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] {B : Set X} (o : OrientedBody X B)
    (t : Bool → C(Tor,X)) (emb : ∀ i, IsClosedEmbedding (t i))
    (sep : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))
    (boundary : B = ⋃ i, range (t i))
    (nonabelian : ∀ x : X, ∃ p q : FundamentalGroup X x, p*q ≠ q*p)
    (r s : Setoid X) (hr : Seifert r) (hs : Seifert s) : FiberIsotopy r s

end SurfaceConcordance.External
namespace SurfaceConcordance.GraphBuild.Cut
open Topology Set Cyclic
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restrict the actual seams of N to either closed region. -/
theorem piece_boundary_tori {P K : Set N} (eq : P ∩ K = ⋃ i, range (cut i)) :
    ∃ t : Bool → C(Tor,↥P), (∀ i, IsClosedEmbedding (t i)) ∧
      (Pairwise fun i j => Disjoint (range (t i)) (range (t j))) ∧
      (Subtype.val ⁻¹' K : Set ↥P) = ⋃ i, range (t i) ∧
      ∀ i z, (t i z).val = cut i z := by
  have both (i : Bool) (z : Tor) : cut i z ∈ P ∩ K := by
    rw [eq]
    exact mem_iUnion.mpr ⟨i,mem_range_self _⟩
  let t : Bool → C(Tor,↥P) := fun i =>
    ⟨fun z => ⟨cut i z,(both i z).1⟩,(cut i).continuous.subtype_mk (fun z => (both i z).1)⟩
  refine ⟨t,fun i => (t i).continuous.isClosedEmbedding ?_,?_,?_,fun _ _ => rfl⟩
  · exact fun _ _ e => (cut_unique (congrArg Subtype.val e)).2
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    exact ne (cut_unique (congrArg Subtype.val e.symm)).1
  · ext p
    constructor
    · intro h
      have m : p.val ∈ P ∩ K := ⟨p.property,h⟩
      rw [eq] at m
      obtain ⟨i,z,e⟩ := mem_iUnion.mp m
      exact mem_iUnion.mpr ⟨i,z,Subtype.ext e⟩
    · intro h
      obtain ⟨i,z,rfl⟩ := mem_iUnion.mp h
      exact (both i z).2

/-- Every Seifert fibration on the first or second actual piece is
ambiently isotopic to its displayed orbit fibration. -/
theorem pieces_unique_fibration :
    (∀ r : Setoid ↥(range piece), Seifert r → FiberIsotopy outerSpin.orbitRel r) ∧
    (∀ s : Setoid ↥other, Seifert s → FiberIsotopy innerSpin.orbitRel s) := by
  let : CompactSpace ↥(range piece) :=
    isCompact_iff_compactSpace.mp (isCompact_range piece.continuous)
  let : ConnectedSpace ↥(range piece) :=
    isConnected_iff_connectedSpace.mp piece_connected.isConnected
  let : ConnectedSpace ↥other := isConnected_iff_connectedSpace.mp other_connected.isConnected
  obtain ⟨t,it,dt,bt,_⟩ := piece_boundary_tori common
  obtain ⟨u,iu,du,bu,_⟩ := piece_boundary_tori ((inter_comm other (range piece)).trans common)
  exact ⟨fun r h => External.afw_unique_fibration bodies.1 t it dt bt pieces_nonabelian.1
    _ r outer_seifert h,
    fun s h => External.afw_unique_fibration bodies.2 u iu du bu pieces_nonabelian.2
      _ s inner_seifert h⟩

end SurfaceConcordance.GraphBuild.Cut
