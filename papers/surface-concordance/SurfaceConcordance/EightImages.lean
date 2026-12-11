import SurfaceConcordance.EightSurgery
import SurfaceConcordance.SevenIndexCoverDouble
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected

set_option Elab.async false
variable {S Z X W Y : Type} [TopologicalSpace S] [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace Y]

def Images (F g : C(S,W)) (p : S) (π : C(S,Y)) (χ : FundamentalGroup Y (π p) →* Bit) : Prop :=
    ∃ (w : g p = F p) (η : FundamentalGroup W (F p) ≃* FundamentalGroup Y (π p)),
      let u := FundamentalGroup.map F p
      let z := FundamentalGroup.mapOfEq g w
      u = z ∧ Function.Injective u ∧ Function.Injective z ∧
      η.toMonoidHom.comp u = FundamentalGroup.map π p ∧
      u.range.index = 2 ∧ u.range = (χ.comp η.toMonoidHom).ker ∧
      u.range.map η.toMonoidHom = χ.ker

theorem push_map (i : C(X,W)) (p : S) (g : C(S,X)) {x : X} (e : g p = x) :
    FundamentalGroup.mapOfEq (i.comp g) (congrArg i e) =
      (FundamentalGroup.map i x).comp (FundamentalGroup.mapOfEq g e) := by
  subst x
  have refl {U : Type} [TopologicalSpace U] (h : C(S,U)) :
      FundamentalGroup.mapOfEq h (rfl : h p = h p) = FundamentalGroup.map h p := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [refl (i.comp g),refl g]
  exact MonoidHom.ext (Qiao.map_comp g i p)

theorem images (p : S) (f : C(S,Z)) (F g : C(S,X))
    (π : C(S,Y)) (χ : FundamentalGroup Y (π p) →* Bit)
    (r : FundamentalGroup Z (f p) →* FundamentalGroup Y (π p))
    (bij : Function.Bijective r) (inj : Function.Injective (FundamentalGroup.map f p))
    (proj : r.comp (FundamentalGroup.map f p) = FundamentalGroup.map π p)
    (ker : (FundamentalGroup.map f p).range.map r = χ.ker)
    (idx : (FundamentalGroup.map f p).range.index = 2)
    (φ : FundamentalGroup Z (f p) ≃* FundamentalGroup X (F p))
    (eq : FundamentalGroup.map F p = φ.toMonoidHom.comp (FundamentalGroup.map f p))
    (e : g p = F p) (eq' : FundamentalGroup.mapOfEq g e = FundamentalGroup.map F p)
    (i : C(X,W)) (he : IsEquivalence i) :
    Images (i.comp F) (i.comp g) p π χ := by
  let j := MulEquiv.ofBijective (FundamentalGroup.map i (F p)) (Interior.map_bijective i he (F p))
  let u := FundamentalGroup.map (i.comp F) p
  let d := φ.trans j
  let η := d.symm.trans (MulEquiv.ofBijective r bij)
  have comp : u = (FundamentalGroup.map i (F p)).comp (FundamentalGroup.map F p) :=
    MonoidHom.ext (Qiao.map_comp F i p)
  have same : u = FundamentalGroup.mapOfEq (i.comp g) (congrArg i e) := by
    rw [push_map i p g e,eq',comp]
  have factor : u = d.toMonoidHom.comp (FundamentalGroup.map f p) := by
    rw [comp,eq]; rfl
  have iu : Function.Injective u := factor.symm ▸ d.injective.comp inj
  have prod : η.toMonoidHom.comp u = r.comp (FundamentalGroup.map f p) := by
    rw [factor]
    apply MonoidHom.ext
    intro x
    exact congrArg r (d.symm_apply_apply _)
  have target : u.range.map η.toMonoidHom = χ.ker := by
    rw [← MonoidHom.range_comp,prod,MonoidHom.range_comp,ker]
  refine ⟨congrArg i e,η,same,iu,?_,prod.trans proj,?_,?_,target⟩
  · exact same ▸ iu
  · change u.range.index = 2
    rw [factor,MonoidHom.range_comp]
    exact (Subgroup.index_map_of_bijective (f:=d.toMonoidHom) d.bijective _).trans idx
  · change u.range = _
    ext x
    change x ∈ u.range ↔ η x ∈ χ.ker
    rw [← target]
    exact ⟨fun h => ⟨_,h,rfl⟩,by
      rintro ⟨y,h,e'⟩
      exact (η.injective e') ▸ h⟩

end SurfaceConcordance.CompactExample
