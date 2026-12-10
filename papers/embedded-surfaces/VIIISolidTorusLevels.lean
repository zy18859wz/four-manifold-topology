import VIIITorusInjection

/-! Marked radial levels of a topologically embedded solid torus. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels
open RimIncidence RoofStep
abbrev Torus := Circle × Circle
abbrev Solid := Circle × Disk

structure Tube (K : ClassicalKnot) where
  map : C(Solid,StandardSphere 3)
  embedded : IsEmbedding map
  core : range (fun z : Circle => map (z,origin)) = range K.val

namespace Tube
variable {K : ClassicalKnot} (E : Tube K)

def point (r : unitInterval) (s : Circle) : Disk :=
  ⟨r.val • (s:ℂ),Metric.mem_closedBall.mpr (by simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.2.1] using r.2.2)⟩

@[fun_prop] theorem continuous_point : Continuous (fun w : unitInterval × Circle => point w.1 w.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
@[simp] theorem point_one (s : Circle) : point 1 s = fiberDisk s := by
  apply Subtype.ext; simp [point,fiberDisk]
@[simp] theorem point_zero (s : Circle) : point 0 s = origin := by
  apply Subtype.ext; simp [point,origin]

theorem outside (b : Circle) (d : Disk) (hd : (d:ℂ) ≠ 0) : E.map (b,d) ∉ range K.val := by
  rw [←E.core]
  rintro ⟨x,hx⟩
  exact hd (congrArg (fun t : Solid => (t.2:ℂ)) (E.embedded.injective hx)).symm

private def blend (t r : unitInterval) : unitInterval :=
  ⟨(1-t.val)*r.val+t.val,⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) r.2.1) t.2.1,by nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr r.2.2)]⟩⟩

@[fun_prop] private theorem continuous_blend : Continuous (fun w : unitInterval × unitInterval => blend w.1 w.2) := by
  apply Continuous.subtype_mk; fun_prop
private theorem le_blend (t r : unitInterval) : r.val≤(blend t r).val := by
  change _ ≤ (1-t.val)*r.val+t.val
  nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr r.2.2)]
@[simp] private theorem blend_zero (r : unitInterval) : blend 0 r=r := by ext; simp [blend]
@[simp] private theorem blend_one (r : unitInterval) : blend 1 r=1 := by ext; simp [blend]

def parametrized {Y : Type} [TopologicalSpace Y] (b s : C(Y,Circle)) (r : C(Y,unitInterval))
    (positive : ∀x,0<(r x).val) : C(Y,OpenComplement K.val) :=
  ⟨fun x=>⟨E.map (b x,point (r x) (s x)), E.outside _ _
    (smul_ne_zero (positive x).ne' (s x).coe_ne_zero)⟩,
    (E.map.continuous.comp (b.continuous.prodMk (continuous_point.comp (r.continuous.prodMk s.continuous)))).subtype_mk _⟩

def boundary : C(Torus,OpenComplement K.val) :=
  E.parametrized .fst .snd (.const _ 1) (fun _=>show (0:ℝ)<1 from one_pos)

theorem boundary_apply (w : Torus) : (E.boundary w).val=E.map (w.1,fiberDisk w.2) := by
  change E.map (w.1,point 1 w.2)=_; rw [point_one]

/-- Move each positive radial level out to radius one while fixing the
angular and longitudinal parameters. -/
def expand {Y : Type} [TopologicalSpace Y] (b s : C(Y,Circle)) (r : C(Y,unitInterval)) (h : ∀x,0<(r x).val) :
    (E.parametrized b s r h).Homotopy (E.boundary.comp (b.prodMk s)) where
  toFun := E.parametrized (b.comp .snd) (s.comp .snd)
    ⟨fun w => blend w.1 (r w.2),continuous_blend.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))⟩
    (fun w=>(h w.2).trans_le (le_blend ..))
  continuous_toFun := by apply ContinuousMap.continuous
  map_zero_left x := by
    apply Subtype.ext
    change E.map (b x,point (blend 0 (r x)) (s x))=_
    rw [blend_zero]; rfl
  map_one_left x := by
    apply Subtype.ext
    change E.map (b x,point (blend 1 (r x)) (s x))=_
    rw [blend_one]; rfl

/-- The standard consequence of invariance of domain used here. Both
domain and target are ordinary three-manifolds without boundary. -/
def InteriorOpenness : Prop := ∀ f : C(Circle × Metric.ball (0:ℂ) 1,StandardSphere 3),
  Injective f → IsOpenMap f

def restrictInterior : C(Circle × Metric.ball (0:ℂ) 1,Solid) :=
  ⟨fun w=>(w.1,⟨w.2.val,Metric.ball_subset_closedBall w.2.2⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

theorem open_core (inv : InteriorOpenness) : ∃ U : Set (StandardSphere 3), IsOpen U ∧
    range K.val ⊆ U ∧ U ⊆ range E.map := by
  let f:=E.map.comp restrictInterior
  have i : Injective restrictInterior := fun x y h=>Prod.ext (congrArg (fun t : Solid=>t.1) h)
    (Subtype.ext (congrArg (fun z : Solid=>(z.2:ℂ)) h))
  refine ⟨range f,(inv f (E.embedded.injective.comp i)).isOpen_range,?_,?_⟩
  · rw [←E.core]
    rintro _ ⟨z,rfl⟩
    exact ⟨(z,⟨0,by simp⟩),rfl⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨restrictInterior z,rfl⟩

end Tube

abbrev InteriorOpenness := Tube.InteriorOpenness
end EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels.Tube.expand
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels.Tube.open_core
