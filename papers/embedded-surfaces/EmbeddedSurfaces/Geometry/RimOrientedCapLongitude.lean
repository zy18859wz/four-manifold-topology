import EmbeddedSurfaces.Geometry.RimOrientedCapBoundary
import EmbeddedSurfaces.Geometry.RimDisjointMeridian

/-! Traversing the first coordinate once in its positive circle orientation
gives the long knot's framed longitude with an explicit endpoint track. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
open RimIncidence FramedTube
variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)

def parallel (r : Width s) (w : Circle) : C(Circle,Cutoff.SliceExterior k) :=
  (boundary T r).comp ((ContinuousMap.id _).prodMk (.const _ w))

def fiber (r : Width s) : C(Circle,Cutoff.SliceExterior k) :=
  (boundary T r).comp ((ContinuousMap.const _ 1).prodMk (.id _))

private def top : Path (1:Circle) (Circle.exp Real.pi) where
  toFun t := Circle.exp (Real.pi*t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private def bottom : Path (Circle.exp Real.pi) 1 where
  toFun t := Circle.exp (Real.pi+Real.pi*t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    change Circle.exp (Real.pi+Real.pi*1)=1
    rw [mul_one,←two_mul]
    simp

private theorem one_turn : top.trans bottom=Cutoff.turn := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split <;> apply congrArg Circle.exp
  · change Real.pi*(2*t.val)=2*Real.pi*t.val
    ring
  · change Real.pi+Real.pi*(2*t.val-1)=2*Real.pi*t.val
    ring

private def ease (t : unitInterval) : unitInterval :=
  ⟨(1-Real.cos (Real.pi*t.val))/2, by constructor <;> linarith [Real.cos_le_one (Real.pi*t.val), Real.neg_one_le_cos (Real.pi*t.val)]⟩

private theorem ease_cont : Continuous ease := by unfold ease; fun_prop
private theorem ease_zero : ease 0=0 := by apply Subtype.ext; simp [ease]
private theorem ease_one : ease 1=1 := by apply Subtype.ext; norm_num [ease]

theorem at_exit (w : Circle) : parallel T cutoffWidth w 1 = endCircle s w := by
  apply Subtype.ext
  change (boundary T _ (1,w)).val=_
  rw [cutoff_upper T 1 w (by simp)]
  simp [Cutoff.rimCircle,Cutoff.shellInclusion]

private theorem at_entry (w : Circle) : parallel T cutoffWidth w (Circle.exp Real.pi) =
    s.shellInclusion (s.rimCircle (-s.d) w) := by
  apply Subtype.ext
  change (boundary T _ (Circle.exp Real.pi,w)).val=_
  rw [cutoff_upper T _ _ (by simp [Complex.exp_pi_mul_I])]
  simp [Complex.exp_pi_mul_I,Cutoff.rimCircle,Cutoff.shellInclusion]

private theorem upper_arc (w : Circle) :
    ((top.map (parallel T cutoffWidth w).continuous).cast (at_exit T w).symm (at_entry T w).symm).Homotopic
    (oldCrossing (s:=s) w).symm := by
  have eqn : (top.map (parallel T cutoffWidth w).continuous).cast (at_exit T w).symm (at_entry T w).symm =
      (oldCrossing (s:=s) w).symm.reparam ease ease_cont ease_zero ease_one := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (boundary T _ (top t,w)).val=_
    have nonneg : 0≤((top t:Circle):ℂ).im := by
      change 0 ≤ (Circle.exp (Real.pi*t.val):ℂ).im
      rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
        (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
    rw [cutoff_upper T _ _ nonneg]
    apply Prod.ext
    · change s.d * (Circle.exp (Real.pi*t.val):ℂ).re =
        (1-(1-(ease t).val)) * (-s.d) + (1-(ease t).val)*s.d
      rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
      dsimp [ease]
      ring
    · rfl
  rw [eqn]
  exact ⟨(Path.Homotopy.reparam _ ease ease_cont ease_zero ease_one).symm⟩

private theorem lower_arc (w : Circle) :
    ((bottom.map (parallel T cutoffWidth w).continuous).cast (at_entry T w).symm (at_exit T w).symm).Homotopic
    (T.newCrossing w) := by
  have eqn : (bottom.map (parallel T cutoffWidth w).continuous).cast (at_entry T w).symm (at_exit T w).symm =
      (T.newCrossing w).reparam ease ease_cont ease_zero ease_one := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (boundary T _ (bottom t,w)).val=_
    have nonpos : ((bottom t:Circle):ℂ).im≤0 := by
      change (Circle.exp (Real.pi+Real.pi*t.val):ℂ).im≤0
      rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_add,Real.sin_pi,Real.cos_pi]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
        (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
      linarith
    rw [boundary_lower T _ _ _ nonpos]
    change T.tube (s.d*(Circle.exp (Real.pi+Real.pi*t.val):ℂ).re,(w:ℂ)) =
      T.tube ((1-(ease t).val)*(-s.d)+(ease t).val*s.d,(w:ℂ))
    apply congrArg (fun x : ℝ => T.tube (x,(w:ℂ)))
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_add,Real.cos_pi,Real.sin_pi]
    dsimp [ease]
    ring
  rw [eqn]
  exact ⟨(Path.Homotopy.reparam _ ease ease_cont ease_zero ease_one).symm⟩

/-- At the cutoff the positive first coordinate is the cap-return followed
by the increasing tube parallel, including the existing longitude basing. -/
theorem cutoff_word (w : Circle) :
    toLoop (.mk ((Cutoff.turn.map (parallel T cutoffWidth w).continuous).cast
      (at_exit T w).symm (at_exit T w).symm)) = T.framedLongitude w := by
  apply toPathClass_injective
  rw [←one_turn,Path.map_trans]
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  exact Path.Homotopic.Quotient.eq.mpr ((upper_arc T w).hcomp (lower_arc T w))

theorem cutoff_meridian : fiber T cutoffWidth=endCircle s := by
  exact ContinuousMap.ext (at_exit T)

def compareParallel (r : Width s) (w : Circle) :
    (parallel T cutoffWidth w).Homotopy (parallel T r w) :=
  (expand T r).compContinuousMap ((ContinuousMap.id _).prodMk (.const _ w))

open DisjointMeridian

/-- The right-end track for the change of cutting radius. -/
def track (r : Width s) (w : Circle) : Path (endCircle s w) (parallel T r w 1) :=
  ((compareParallel T r w).evalAt 1).cast (at_exit T w).symm rfl

private theorem travel {Y : Type} [TopologicalSpace Y] {f g : C(Circle,Y)}
    (H : f.Homotopy g) {x : Y} (e : x=f 1) :
    atStart ((H.evalAt 1).cast e rfl) (meridian g 1) =
      toLoop (.mk ((Cutoff.turn.map f.continuous).cast e e)) := by
  subst x
  rw [Path.cast_rfl_rfl,Path.cast_rfl_rfl]
  have h := Based.homotopy H 1 (.mk (H.evalAt 1)) ((winding (1:Circle)).symm (.ofAdd 1))
  rw [Path.Homotopic.Quotient.trans_symm, Based.based_refl] at h
  change mapBasedLoops g (.mk (H.evalAt 1)) _ = _
  rw [←h,←Cutoff.winding_turn,MulEquiv.symm_apply_apply]
  rfl

theorem boundary_longitude (r : Width s) (w : Circle) :
    atStart (track T r w) (meridian (parallel T r w) 1) = T.framedLongitude w :=
  (travel (compareParallel T r w) (at_exit T w).symm).trans (cutoff_word T w)

private theorem cast_circle {Y : Type} [TopologicalSpace Y] {f g : C(Circle,Y)} (e : f=g) :
    toLoop (.mk ((Cutoff.turn.map f.continuous).cast (congrArg (fun u : C(Circle,Y) => u 1) e).symm
      (congrArg (fun u : C(Circle,Y) => u 1) e).symm)) = meridian g 1 := by
  subst g
  rw [Path.cast_rfl_rfl,meridian,←Cutoff.winding_turn,MulEquiv.symm_apply_apply]
  rfl

theorem boundary_meridian (r : Width s) :
    atStart (track T r 1) (meridian (fiber T r) 1) = meridian (endCircle s) 1 := by
  let H := (expand T r).compContinuousMap ((ContinuousMap.const Circle (1:Circle)).prodMk (.id Circle))
  exact (travel H (at_exit T 1).symm).trans (cast_circle (cutoff_meridian T))

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.cutoff_word
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.cutoff_meridian

#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.boundary_longitude
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.boundary_meridian
