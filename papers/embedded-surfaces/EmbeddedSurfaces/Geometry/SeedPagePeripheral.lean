import EmbeddedSurfaces.Geometry.SeedCircleRegions
import EmbeddedSurfaces.Topology.RimIncidence

/-! Integral, oriented edge coordinates for the page presentation, using
the increasing angular coordinate of the explicit geometric boundary. -/
noncomputable section
open Set Topology Function OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking BoundaryCircles RimIncidence
variable {g : ℕ} {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
variable (e : perimeter g ≃ₜ κ × Clock) (j : κ)
local notation "D" => circleRegions e
local notation "P" => cover D
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
private instance middle_contractible : ContractibleSpace Middle :=
  (convex_Ioo ..).contractibleSpace ⟨1/2,by constructor <;> norm_num⟩

/-- A positive turn in the boundary circle is +1. The transverse open
interval has trivial fundamental group. -/
def edgeWinding : (P).OverlapGroup () j ≃* Multiplicative ℤ := by
  let x := (P).overlapBasepoint () j
  let q := annulus e j x
  let F := RimIncidence.loopEquiv (annulus e j).toHomotopyEquiv x
  let proj : Loops Clock q.1 × Loops Middle q.2 ≃* Loops Clock q.1 :=
    MulEquiv.ofBijective (MonoidHom.fst ..) ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _),
      fun y => ⟨(y,1),rfl⟩⟩
  exact ((F.trans (RimIncidence.product q.1 q.2)).trans proj).trans
    ((AddCircle.windingNumberIso _).op.trans MulOpposite.opMulEquiv.symm)

/-- Image of the actual positive once-around turn in the based page group. -/
def positiveBoundary : Loops (Page g) (south g) :=
  peripheral D j ((edgeWinding e j).symm (.ofAdd 1))

theorem peripheral_range : (peripheral D j).range=Subgroup.zpowers (positiveBoundary e j) := by
  apply le_antisymm
  swap
  · apply Subgroup.zpowers_le.mpr
    exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  let n := ((edgeWinding e j) x).toAdd
  refine ⟨n,?_⟩
  change (peripheral D j ((edgeWinding e j).symm (.ofAdd 1))) ^ n=_
  rw [←map_zpow]
  apply congrArg
  apply (edgeWinding e j).injective
  rw [map_zpow,MulEquiv.apply_symm_apply]
  exact (MonoidHom.apply_mint _ (MonoidHom.id _) ((edgeWinding e j) x)).symm

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.edgeWinding
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.peripheral_range
