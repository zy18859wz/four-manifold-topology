import SurfaceConcordance.BlockBoundary

/-! Use the two actual surface parametrizations as the two edge spaces.
The old block inclusion and the character remain the original maps. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sm : C(Surface,↥edge) :=
  ⟨fun s => ⟨levelMap 0 s,.inl (minus_eq ▸ mem_range_self s)⟩,
    (levelMap 0).continuous.subtype_mk _⟩
def sp : C(Surface,↥edge) :=
  ⟨fun s => ⟨plusMap s,.inr (plus_eq ▸ mem_range_self s)⟩,plusMap.continuous.subtype_mk _⟩
def boundaryPair : Bool → C(Surface,↥edge)
  | false => sm
  | true => sp

theorem boundary_inj (i : Bool) : Function.Injective (boundaryPair i) := by
  cases i
  · exact fun _ _ h => level_inj 0 (congrArg Subtype.val h)
  · exact fun _ _ h => plus_inj (congrArg Subtype.val h)
theorem boundary_disjoint : Pairwise fun i j => Disjoint (range (boundaryPair i)) (range (boundaryPair j)) := by
  have h : Disjoint (range sm) (range sp) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp levels_disjoint (mem_range_self x) ⟨y,congrArg Subtype.val e⟩
  rintro (_|_) (_|_) ne
  · contradiction
  · exact h
  · exact h.symm
  · contradiction

theorem boundary_all (a : ↥edge) : ∃ i s, boundaryPair i s = a := by
  have h : a.val ∈ edge := a.property
  change a.val ∈ minus ∪ plus at h
  rw [← minus_eq,← plus_eq] at h
  rcases h with ⟨x,hx⟩|⟨x,hx⟩
  · exact ⟨false,x,Subtype.ext hx⟩
  · exact ⟨true,x,Subtype.ext hx⟩

theorem boundary_pi (i : Bool) (s : Surface) :
    Function.Injective (FundamentalGroup.map (duplicate.left.comp (boundaryPair i)) s) := by
  cases i
  · exact level_pi 0 s
  · exact plus_pi s

theorem double_aspherical : HasContractibleCover N := by
  obtain ⟨c,_⟩ := surface_closed.2
  exact (External.aspherical_pushout duplicate boundaryPair boundary_inj boundary_disjoint
    boundary_all block_oriented.kind block_oriented.kind (.inl ⟨2,⟨c⟩⟩)
    block_aspherical block_aspherical surface_asph boundary_pi boundary_pi).1

theorem double_torsion_free (x : N) (γ : FundamentalGroup N x)
    (k : ℕ) (hk : 0 < k) (e : γ ^ k = 1) : γ = 1 :=
  External.aspherical_torsion_free double_oriented double_aspherical x γ k hk e

theorem y_aspherical : HasContractibleCover (N × Cycle) := prod_asph double_aspherical circle_asph
end SurfaceConcordance.GraphBuild
