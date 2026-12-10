import TubeCoverHomology
import EmbeddedSurfaces.Geometry.RimCodimension
import EmbeddedSurfaces.Geometry.NormalCollarSection

/-! Zero map on integral singular first homology from a derived-valued
geometric push-off in traversal-order fundamental groups. -/
noncomputable section
open Topology ContinuousMap OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne
namespace EmbeddedSurfaces.Geometry.Rim
open RimIncidence Group.Abelianization

theorem first_homology_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X,Y)) (q : X)
    (h : ∀ x, of (onLoops f q x)=1) :
    (integralHomology 1).map (TopCat.ofHom f)=0 := by
  let F := FundamentalGroup.map f q
  let E := (MulEquiv.inv' (FundamentalGroup Y (f q))).symm.abelianizationCongr
  have null (x : FundamentalGroup X q) : of (F x)=1 := by
    have hp := congrArg E (h (MulOpposite.op x⁻¹))
    change of ((F x⁻¹)⁻¹) = E 1 at hp
    simpa only [map_inv,inv_inv,map_one] using hp
  let U := hurewiczHomologyAddEquiv (X:=TopCat.of X) q
  let V := hurewiczHomologyAddEquiv (X:=TopCat.of Y) (f q)
  ext y
  obtain ⟨a,rfl⟩ := U.surjective y
  obtain ⟨x,hx⟩ := Group.Abelianization.surjective_of _ a.toMul
  have ha : Group.Abelianization.map F a.toMul=1 := by rw [←hx,map_of,null]
  have nat := homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom f) a
  change (integralHomology 1).map (TopCat.ofHom f) (U a)=V (.ofMul (Group.Abelianization.map F a.toMul)) at nat
  rw [ha] at nat
  exact nat.trans (map_zero V)

theorem section_first_homology_zero {X : ClosedOriented 4} (F : SurfaceIn X)
    (B : ProductTube F.parametrization) (q : F.surface.carrier)
    (h : ∀ x, of (onLoops (B.unitSection (.const _ 1)) q x)=1) :
    (integralHomology 1).map (TopCat.ofHom (B.unitSection (.const _ 1)))=0 := by
  let : LocallyPathConnectedSpace F.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (Euclid 2) F.surface.carrier
  let : PathConnectedSpace F.surface.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let := surfaceComplement_pathConnected F
  exact first_homology_zero _ q h

end EmbeddedSurfaces.Geometry.Rim
#print axioms EmbeddedSurfaces.Geometry.Rim.section_first_homology_zero
