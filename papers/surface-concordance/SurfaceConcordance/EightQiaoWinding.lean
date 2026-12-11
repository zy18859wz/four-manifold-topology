import SurfaceConcordance.EightQiaoSum

/-! Recovery of the original spatial label and the *signed* integer in
an angular double pair directly from the two sheets of the product lift. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised CategoryTheory
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def circleProjection : C(ℝ,Raised.Circle) :=
  ⟨_,(AddCircle.isCoveringMap_coe (1:ℝ)).continuous⟩

theorem join_class {Y : Type*} [TopologicalSpace Y] {v x y : Y} (a : Path v x) (b : Path v y)
    (e : x = y) :
    (End.of (FundamentalGroupoid.fromPath ⟦a⟧ ≫ eqToHom (congrArg FundamentalGroupoid.mk e) ≫
      inv (FundamentalGroupoid.fromPath ⟦b⟧)) : FundamentalGroup Y v) =
      FundamentalGroup.fromPath ⟦a.trans (b.cast rfl e).symm⟧ := by
  subst y
  rw [eqToHom_refl,Category.id_comp,← Groupoid.inv_eq_inv]
  rfl

theorem winding_formula {x y : ℝ} (a : Path (0:ℝ) x) (b : Path (0:ℝ) y)
    (e : (x : Raised.Circle) = (y : Raised.Circle)) :
    (AddCircle.windingNumber (loopFromPaths (FundamentalGroupoid.map circleProjection)
       (FundamentalGroupoid.fromPath ⟦a⟧) (FundamentalGroupoid.fromPath ⟦b⟧)
       (congrArg FundamentalGroupoid.mk e)) : ℝ) = x-y := by
  let q := circleProjection
  let c : Path (x-y) x :=
    (b.map (continuous_id.add (continuous_const (y:=x-y)))).cast (by simp) (by simp)
  have eq : c.map q.continuous = ((b.map q.continuous).cast rfl e).cast (by
      change ((x-y:ℝ) : Raised.Circle) = ((0:ℝ) : Raised.Circle)
      rw [AddCircle.coe_sub,e,sub_self,AddCircle.coe_zero]) rfl := by
    ext t
    change ((b t + (x-y) : ℝ) : Raised.Circle) = (b t : Raised.Circle)
    rw [AddCircle.coe_add,AddCircle.coe_sub,e,sub_self,add_zero]
  let d := a.trans c.symm
  have lift : (↑) ∘ d = (a.map q.continuous).trans ((b.map q.continuous).cast rfl e).symm := by
    change ⇑(d.map q.continuous) = _
    dsimp only [d]
    rw [Path.map_trans,← Path.map_symm,eq]
    rfl
  change (AddCircle.windingNumber (End.of
    (FundamentalGroupoid.fromPath ⟦a.map q.continuous⟧ ≫ eqToHom (congrArg FundamentalGroupoid.mk e) ≫
      inv (FundamentalGroupoid.fromPath ⟦b.map q.continuous⟧))) : ℝ) = _
  refine (congrArg (fun g : FundamentalGroup Raised.Circle (q 0) => (AddCircle.windingNumber g : ℝ))
    (join_class (a.map q.continuous) (b.map q.continuous) e)).trans ?_
  have w := AddCircle.windingNumber_eq_div _ d.toContinuousMap lift
  refine w.trans ?_
  change (d 1 - d 0) / (1:ℝ) = x-y
  rw [d.target,d.source,sub_zero,div_one]

end SurfaceConcordance.Qiao.Full
