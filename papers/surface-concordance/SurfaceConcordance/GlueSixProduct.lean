import SurfaceConcordance.GlueSixCharacter

/-! The single character on the actual quotient double times a circle. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open GraphBuild

def sectionN : C(N,N × UnitAddCircle) :=
  (ContinuousMap.id N).prodMk (ContinuousMap.const N 0)

def productBit : FundamentalGroup (N × UnitAddCircle) (baseN,0) →* Bit :=
  (reflection.comp detector).comp (FundamentalGroup.map ContinuousMap.fst (baseN,0))

def coreProduct (n : ℤ) : FundamentalGroup (N × UnitAddCircle) (baseN,0) :=
  FundamentalGroup.map sectionN baseN (coreN n)

theorem section_value (g : FundamentalGroup N baseN) :
    productBit (FundamentalGroup.map sectionN baseN g) = reflection (detector g) := by
  change reflection (detector (FundamentalGroup.map
    (ContinuousMap.fst : C(N × UnitAddCircle,N)) (baseN,0)
       (FundamentalGroup.map sectionN baseN g))) = _
  congr 2
  apply CategoryTheory.End.ext
  change (g.asHom.map sectionN).map (ContinuousMap.fst : C(N × UnitAddCircle,N)) = g.asHom
  generalize g.asHom = h
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective h
  rfl

theorem product_odd (n : ℤ) : productBit (coreProduct n) = oddBit :=
  (section_value (coreN n)).trans (detects.1 n)

theorem product_thick (g : FundamentalGroup (N × UnitAddCircle) (baseN,0))
    (hg : FundamentalGroup.map (ContinuousMap.fst : C(N × UnitAddCircle,N)) (baseN,0) g
      ∈ thickGroup) : productBit g = 1 := detects.2 hg

end SurfaceConcordance.Sum.Glue.Six
