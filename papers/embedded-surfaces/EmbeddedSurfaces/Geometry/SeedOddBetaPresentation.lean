import EmbeddedSurfaces.Geometry.SeedOddCircuitWord
import EmbeddedSurfaces.Algebra.OddChangeAccess

/-! Rebase the second HNN edge along the product-disk arc β₂.
The actual boundary of the disk now maps to the stable letter, with the
original two based page maps preserved. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace EmbeddedSurfaces.Geometry.Seed.OddBetaPresentation
open PageBoundary PageCover ProductMarking OddPeripheralMarks RimIncidence OddDouble
variable (r : ℕ)
local notation "g" => 2*r+1
local notation "q" => Horizontal.upper g (south g)
local notation "C" => (peripheral (oddRegions r) false).range
local notation "W" => (peripheral (oddRegions r) true).range
local notation "V" => Subgroup.zpowers (SeamLongitudes.exceptional r)
local notation "c" => correctionLoop r
local notation "T₀" => oddBridge r (.refl q)
local notation "τ₀" => toLoop (.mk (OddProductDisk.circuit r))

private theorem coord_eq {U : Type*} [Group U] (H : Subgroup U) (e : Zc ≃* H) (x : U)
    (pos : (e (.ofAdd 1)).val=x) : H=Subgroup.zpowers x := by
  ext w
  constructor
  · intro hw
    obtain ⟨z,he⟩ := e.surjective ⟨w,hw⟩
    refine ⟨z.toAdd,?_⟩
    rw [←pos]
    exact congrArg Subtype.val ((MonoidHom.apply_mint _ e.toMonoidHom z).symm.trans he)
  · rintro ⟨z,rfl⟩
    exact H.zpow_mem (pos ▸ (e (.ofAdd 1)).property) z

theorem main_range : C=Subgroup.zpowers (SeamLongitudes.main g (by omega))⁻¹ :=
  coord_eq _ (mainIso r) _ (main_generator r)

theorem exceptional_range : W=(V).map (MulAut.conj c).toMonoidHom := by
  rw [MonoidHom.map_zpowers]
  exact coord_eq _ (otherIso r) _ (other_generator r)

private theorem forward (x) (hx : x∈W) : MulAut.conj c⁻¹ x∈V := by
  rw [exceptional_range] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  exact (show MulAut.conj c⁻¹ ((MulAut.conj c).toMonoidHom w) = w by simp [MulAut.conj_apply,mul_assoc]).symm ▸ hw

private theorem backward (x) (hx : x∈V) : MulAut.conj (c⁻¹)⁻¹ x∈W := by
  rw [exceptional_range,inv_inv]
  exact ⟨x,hx,rfl⟩

def presentation : Loops (surface g) q ≃* Surface C V :=
  (oddPhysical r (.refl q)).trans (changeAccess C W V c⁻¹ (forward r) (backward r))

theorem upper_page (x : Loops (Page g) (south g)) :
    presentation r (mapBasedLoops (Horizontal.upper g) (.refl q) x)=OddDouble.upper C V x := by
  change accessMap C W V c⁻¹ (forward r) (oddPhysical r (.refl q) _) = _
  rw [odd_physical_upper,access_upper]

theorem lower_page (x : Loops (Page g) (south g)) :
    presentation r (mapBasedLoops (Horizontal.lower g) (.mk (Horizontal.lambda g)) x)=OddDouble.lower C V x := by
  change accessMap C W V c⁻¹ (forward r) (oddPhysical r (.refl q) _) = _
  have k := odd_physical_lower r (.refl q) x
  rw [Path.Homotopic.Quotient.refl_trans] at k
  rw [k,access_lower]

/-- In the β₂-based presentation the oriented physical disk circuit is
the stable loop itself. -/
theorem positive_letter : presentation r τ₀=stableLoop C V := by
  have ref : presentation r T₀=OddDouble.upper C V c * stableLoop C V * (OddDouble.lower C V c)⁻¹ := by
    change accessMap C W V c⁻¹ (forward r) ((oddPhysical r (.refl q)) _) = _
    rw [odd_physical_letter,access_stable,map_inv,map_inv,inv_inv]
  have eqn := congrArg (presentation r) (OddCircuitWord.based_word r)
  rw [ref,map_mul,map_mul,map_inv,upper_page,lower_page] at eqn
  exact mul_left_cancel (mul_right_cancel eqn.symm)

end EmbeddedSurfaces.Geometry.Seed.OddBetaPresentation
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBetaPresentation.presentation
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBetaPresentation.positive_letter
