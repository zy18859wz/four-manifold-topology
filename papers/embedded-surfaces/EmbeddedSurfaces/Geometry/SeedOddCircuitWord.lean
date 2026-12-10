import EmbeddedSurfaces.Geometry.SeedOddProductDisk
import EmbeddedSurfaces.Geometry.SeedOddMarkedRoute

/-! Exact change from the marked van Kampen route to the boundary of
the β₂ disk. The access discrepancy acts on both page groups. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.OddCircuitWord
open RimIncidence ProductMarking PageBoundary PageCover OddPeripheralMarks
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable (r : ℕ)
local notation "g" => (2*r+1)
local notation "U" => Horizontal.upper g
local notation "L" => Horizontal.lower g
local notation "λ₀" => Horizontal.lambda g
local notation "α" => exceptionalAccess r
local notation "β" => OddAccess.beta r
local notation "c" => correctionLoop r
local notation "t₀" => oddBridge r (.refl (U (south g)))
local notation "w" => toLoop (.mk (OddProductDisk.circuit r))

private def passage (a : Path (south g) (OddAccess.q₂ r).val) :=
  (a.map (U).continuous).trans ((OddAccess.down r).trans (a.map (L).continuous).symm)

private theorem route_eq : OddMarkedRoute.route r=passage r α := by
  apply Path.ext; funext t
  simp only [OddMarkedRoute.route, passage,Path.trans_apply]
  split
  · rfl
  · split
    · exact OddMarkedRoute.fiber_value r _
    · rfl

/-- Write the stable letter in terms of the actual β₂ boundary and
the same page discrepancy, based at the south vertical on the lower side. -/
theorem based_word : t₀ =
    mapBasedLoops U (.refl _) c * w * (mapBasedLoops L (.mk λ₀) c)⁻¹ := by
  rw [OddMarkedRoute.letter,route_eq]
  have corr : c=toLoop ((.mk α : Arrow _ _) ▷ (.mk β : Arrow _ _).symm) := rfl
  have physical : OddProductDisk.circuit r=(passage r β).trans (λ₀).symm := rfl
  rw [corr,physical]
  apply toPathClass_injective
  simp only [passage,
    toPathClass_toLoop,toPathClass_mul,toPathClass_inv,toPathClass_mapBasedLoops,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_map,
    map_trans,map_rev,rev_trans,rev_rev,rev_refl,Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_assoc,
    left_cancelled]

local notation "C₁" => (peripheral (oddRegions r) false).range
local notation "C₂" => (peripheral (oddRegions r) true).range

/-- Signed stable-letter exponent on the physical fundamental group. -/
def character : Loops (surface g) (U (south g)) →* Zc :=
  (OddDouble.fromPages C₁ C₂ 1 1 (.ofAdd 1 : Zc) (fun _ => rfl) (fun _ => by simp)).comp
    (oddPhysical r (.refl _)).toMonoidHom

/-- The actual fourth-side closure has stable-letter exponent +1
independently of the van Kampen choice of whisker. -/
theorem positive : character r w=.ofAdd 1 := by
  have eqn := congrArg (character r) (based_word r)
  rw [map_mul,map_mul,map_inv] at eqn
  have top : character r (mapBasedLoops U (.refl _) c)=1 := by
    simp only [character, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [odd_physical_upper,OddDouble.fromPages_upper]; rfl
  have bot : character r (mapBasedLoops L (.mk λ₀) c)=1 := by
    simp only [character, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← Path.Homotopic.Quotient.refl_trans (.mk λ₀),odd_physical_lower,OddDouble.fromPages_lower]; rfl
  have stable : character r t₀=.ofAdd 1 := by
    simp only [character, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [odd_physical_letter,OddDouble.fromPages_letter]
  simpa only [stable,top,bot,one_mul,inv_one,mul_one] using eqn.symm

end EmbeddedSurfaces.Geometry.Seed.OddCircuitWord
#print axioms EmbeddedSurfaces.Geometry.Seed.OddCircuitWord.based_word
#print axioms EmbeddedSurfaces.Geometry.Seed.OddCircuitWord.positive
