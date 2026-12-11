import SurfaceConcordance.EightPieceLoops
import SurfaceConcordance.EightJSJConnected

/-! Noncommuting loop pairs in both actual regions. In the inner region
the inclusion of V has a left inverse. The outer region retracts onto
the right-hand square-punctured torus in the genus-two double. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Topology Set MulOpposite
open Klein (V)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cores_noncommuting :
    Klein.core 0 * Klein.core 1 ≠ Klein.core 1 * Klein.core 0 := by
  intro e
  have h := congrArg Klein.piEquiv e
  rw [map_mul,map_mul,Klein.pi_core,Klein.pi_core,← op_mul,← op_mul] at h
  exact (show Klein.step 1 * Klein.step 0 ≠ Klein.step 0 * Klein.step 1 by decide)
    (op_injective h)

/-- An actual inclusion of the twisted interval bundle in the inner region. -/
def bundleIn : C(V,↥other) := first.comp inner

theorem bundleIn_pi (v : V) : Function.Injective (FundamentalGroup.map bundleIn v) :=
  retract_loop bundleIn (retractV.comp ⟨Subtype.val,continuous_subtype_val⟩) rfl v

theorem tile_nonabelian : ∃ u v : FundamentalGroup Tile TileLoops.origin, u*v ≠ v*u := by
  obtain ⟨d,h,l,r⟩ := TileLoops.axes
    (Klein.projected (g:=Klein.step 0) (Klein.coreLift 0))
    (Klein.projected (g:=Klein.step 1) (Klein.coreLift 1))
  refine ⟨FundamentalGroup.fromPath ⟦TileLoops.across⟧,
    FundamentalGroup.fromPath ⟦TileLoops.upward⟧,?_⟩
  intro e
  have he := congrArg (FundamentalGroup.mapOfEq d h) e
  rw [map_mul,map_mul,l,r] at he
  exact cores_noncommuting he

def rightOutside : C(Tile,↥outside) :=
  ⟨fun p => ⟨doubleTile.R p,by rw [outside_formula]; exact .inr (mem_range_self p)⟩,
    doubleTile.R.continuous.subtype_mk (fun p => by rw [outside_formula]; exact .inr (mem_range_self p))⟩

def rightIn : C(Tile,↥(range piece)) :=
  ⟨fun p => outsideProduct (rightOutside p,0),
    outsideProduct.continuous.comp (rightOutside.continuous.prodMk continuous_const)⟩

def rightBack : C(↥(range piece),Tile) := foldTile.comp
  ⟨fun p => (outsideProduct.symm p).1.val,
    continuous_subtype_val.comp outsideProduct.symm.continuous.fst⟩

theorem rightIn_pi (x : Tile) : Function.Injective (FundamentalGroup.map rightIn x) := by
  apply retract_loop rightIn rightBack _ x
  apply ContinuousMap.ext
  intro p
  change foldTile (outsideProduct.symm (outsideProduct (rightOutside p,0))).1.val = p
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem noncommuting_of_map {G X : Type} [Group G] [TopologicalSpace X]
    [PathConnectedSpace X] {y : X} (f : G →* FundamentalGroup X y) (i : Function.Injective f)
    {u v : G} (ne : u*v ≠ v*u) (x : X) :
    ∃ p q : FundamentalGroup X x,p*q ≠ q*p := by
  let a := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  refine ⟨a (f u),a (f v),?_⟩
  rw [← map_mul,← map_mul,← map_mul,← map_mul]
  exact fun h => ne (i (a.injective h))

/-- Both pieces have nonabelian fundamental group at every base point.
The loops that detect this in the second piece come from V itself. -/
theorem pieces_nonabelian :
    (∀ x : ↥(range piece), ∃ p q : FundamentalGroup ↥(range piece) x,p*q ≠ q*p) ∧
    (∀ x : ↥other, ∃ p q : FundamentalGroup ↥other x,p*q ≠ q*p) := by
  let : PathConnectedSpace ↥(range piece) := isPathConnected_iff_pathConnectedSpace.mp piece_connected
  let : PathConnectedSpace ↥other := isPathConnected_iff_pathConnectedSpace.mp other_connected
  obtain ⟨u,v,h⟩ := tile_nonabelian
  exact ⟨noncommuting_of_map _ (rightIn_pi _) h,
    noncommuting_of_map _ (bundleIn_pi _) cores_noncommuting⟩

end SurfaceConcordance.GraphBuild.Cut
