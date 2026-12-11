import SurfaceConcordance.MoveCircle

/-! Lift the entire tubular parametrization in the given global cover.
The lift at the upper edge of the radial annulus is forced by the
specified initial surface lift. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
variable (B : Patch f) {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    (i : C(X,W)) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)

def retract (t : I) (q : Chart) : Chart :=
  (q.1,q.2.1,1-t.val+t.val*q.2.2.1,t.val*q.2.2.2)

def base (y : Cylinder) : Chart := (y.1,y.2,1,0)

def deformation : C(I × Chart,W) :=
  ⟨fun z => i (B.P (retract z.1 z.2)),by unfold retract; fun_prop⟩

def edge : C(Chart,E) := ⟨fun z => F (B.j (z.1,z.2.1)), by fun_prop⟩

include hf in
theorem start (q : Chart) : B.deformation i (0,q) = p (B.edge F q) := by
  change i (B.P (retract 0 q)) = (p ∘ F) (B.j (q.1,q.2.1))
  rw [hf,ContinuousMap.comp_apply,B.initial]
  simp [retract]

def tubeLift : C(Chart,E) :=
  (hp.liftHomotopy (B.deformation i) (B.edge F) (B.start i p F hf)).comp
    ((ContinuousMap.const Chart 1).prodMk (.id _))

theorem tube_proj (q : Chart) : p (B.tubeLift i p hp F hf q) = i (B.P q) := by
  have h := congrFun (hp.liftHomotopy_lifts (B.deformation i) (B.edge F) (B.start i p F hf)) (1,q)
  exact h.trans (congrArg (fun z => i (B.P z)) (show retract 1 q = q by simp [retract]))

theorem at_edge (y : Cylinder) : B.tubeLift i p hp F hf (base y) = F (B.j y) := by
  let L := hp.liftHomotopy (B.deformation i) (B.edge F) (B.start i p F hf)
  have eq (t : I) : p (L (t,base y)) = i (B.P (base y)) := by
    have h := congrFun (hp.liftHomotopy_lifts (B.deformation i) (B.edge F) (B.start i p F hf)) (t,base y)
    exact h.trans (congrArg (fun z => i (B.P z))
      (show retract t (base y) = base y by simp [retract,base]))
  exact (hp.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
    (fun a b => (eq a).trans (eq b).symm) 1 0).trans
      (hp.liftHomotopy_zero (B.deformation i) (B.edge F) (B.start i p F hf) (base y))

variable (c : Continuous B.move)

def lifted : C(S × I,E) := ((B.track c).intoAmbient i).liftFrom p hp F hf

theorem lifted_patch (y : Cylinder) (t : I) :
    B.lifted i p hp F hf c (B.j y,t) = B.tubeLift i p hp F hf (model t y) := by
  have tm := collaredTime_smooth.continuous
  have ct := cutoff_smooth.continuous
  have cm : Continuous (fun r : I => model r y) := by unfold model liftMove; fun_prop
  apply congrFun (hp.eq_of_comp_eq
    ((B.lifted i p hp F hf c).continuous.comp (continuous_const.prodMk continuous_id))
    ((B.tubeLift i p hp F hf).continuous.comp cm) ?_ 0 ?_) t
  · funext r
    exact (((B.track c).intoAmbient i).liftFrom_projects p hp F hf (B.j y,r)).trans
      ((congrArg i (B.on_patch y r)).trans (B.tube_proj i p hp F hf _).symm)
  · exact (((B.track c).intoAmbient i).liftFrom_start p hp F hf (B.j y)).trans (by
      change F (B.j y) = B.tubeLift i p hp F hf (model 0 y)
      rw [model_initial]; exact (B.at_edge i p hp F hf y).symm)

theorem at_center (x : UnitAddCircle) :
    B.lifted i p hp F hf c (B.point x) = B.tubeLift i p hp F hf (center x) := by
  rw [point, site,B.lifted_patch]
  exact congrArg _ (show model middle (x,0) = center x by
    change liftMove cutoff 1 1 (collaredTime (1/2)) (x,0) = center x
    rw [collaredTime_middle (by norm_num) (by norm_num)]
    simp [liftMove,cutoff_at_zero,center])

def radial : Path (base (0,0)) (center 0) where
  toFun t := (0,0,1-t.val,0)
  continuous_toFun := by fun_prop
  source' := by simp [base]
  target' := by simp [center]

def spoke : Path (F (B.site 0)) (B.tubeLift i p hp F hf (center 0)) :=
  (radial.map (B.tubeLift i p hp F hf).continuous).cast (B.at_edge i p hp F hf (0,0)).symm rfl

def halfArc : Path (B.tubeLift i p hp F hf (center 0)) (B.tubeLift i p hp F hf (center half)) :=
  coreArc.map (B.tubeLift i p hp F hf).continuous

theorem close : p (B.tubeLift i p hp F hf (center half)) = p (B.tubeLift i p hp F hf (center 0)) := by
  rw [B.tube_proj,B.tube_proj]
  apply congrArg i
  rw [B.fibers]
  right
  simp [deck,center,half_add_half]

variable {v : E} (α : Path v (F (B.site 0)))

/-- The actual core loop. The lifted access traverses the surface up to
the boundary circle and then travels radially to the core. The outgoing
path continues for half a turn upstairs, one full turn downstairs. -/
def basedCore : FundamentalGroup W (p v) :=
  let a := α.trans (B.spoke i p hp F hf)
  loopFromPaths (FundamentalGroupoid.map p)
    (FundamentalGroupoid.fromPath ⟦a.trans (B.halfArc i p hp F hf)⟧)
    (FundamentalGroupoid.fromPath ⟦a⟧)
    (congrArg FundamentalGroupoid.mk (B.close i p hp F hf))

variable [PathConnectedSpace E]
theorem label_at_center :
    fiberPairLabel p v (B.tubeLift i p hp F hf (center half)) (B.tubeLift i p hp F hf (center 0))
      (B.close i p hp F hf) = label (pointedSubgroup p v) (B.basedCore i p hp F hf α) :=
  fiberPairLabel_eq_of_paths p v _ ((α.trans (B.spoke i p hp F hf)).trans (B.halfArc i p hp F hf))
    (α.trans (B.spoke i p hp F hf))

theorem chart_injective (hi : Function.Injective i) (nontriv : B.basedCore i p hp F hf α ∉ pointedSubgroup p v) :
    Function.Injective (B.tubeLift i p hp F hf) := by
  let Q := B.tubeLift i p hp F hf
  intro a b hab
  have coincide (u : Chart) : p (Q (deck u)) = p (Q u) := by
    unfold Q
    rw [B.tube_proj,B.tube_proj]
    exact congrArg i ((B.fibers _ _).mpr (Or.inr (deck_involutive u).symm))
  by_cases same : b = a
  · exact same.symm
  have ap : i (B.P a) = i (B.P b) :=
    (B.tube_proj i p hp F hf a).symm.trans ((congrArg p hab).trans (B.tube_proj i p hp F hf b))
  have e := ((B.fibers a b).mp (hi ap)).resolve_left same
  have comm : Q ∘ deck = Q :=
    hp.eq_of_comp_eq (Q.continuous.comp (by unfold deck; fun_prop)) Q.continuous
      (funext coincide) a ((congrArg Q e.symm).trans hab.symm)
  have bad : Q (center half) = Q (center 0) := by
    simpa only [Function.comp_apply,deck,center,zero_add,neg_zero] using congrFun comm (center 0)
  exact (nontriv ((label_identity_iff _ _).mp ((B.label_at_center i p hp F hf α).symm.trans
    ((fiberPairLabel_identity_iff p v hp (B.close i p hp F hf)).mpr bad)))).elim

end Patch
end SurfaceConcordance.Band
