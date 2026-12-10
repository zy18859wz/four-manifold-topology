import EmbeddedSurfaces.Paper.RimPresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Move the peripheral circle out to a straight tail, then shrink its radius.
The orientation check uses the homological orientation of two explicitly
specified charts of the pair. -/

noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim
namespace Cutoff

variable {k : LongArc} (s : Cutoff k)

private theorem outside_of_axial {u : ℝ} (hu : s.radius < u) (z : ℂ) :
    s.radius < ‖((u,z) : Slice)‖ := by
  exact hu.trans_le ((le_abs_self u).trans (le_max_left _ _))

private def point (u r : ℝ) (z : Circle) (hr : 0 < r) (ho : s.radius < ‖((u,r • (z : ℂ)) : Slice)‖) :
    SliceExterior k :=
  ⟨(u,r • (z : ℂ)), (k.off_axis_iff s.large s.bounded ho).2 (smul_ne_zero hr.ne' (Circle.coe_ne_zero z))⟩

private theorem outside_of_radial (u : ℝ) (z : Circle) :
    s.radius < ‖((u,s.d • (z : ℂ)) : Slice)‖ := by
  simpa [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos s.hd] using
    (s.hr.trans_le (le_max_right ‖u‖ s.d))

private def moved : C(Circle, SliceExterior k) :=
  ⟨fun z => s.point s.d s.d z s.hd (s.outside_of_axial s.hr _), by
    apply Continuous.subtype_mk; fun_prop⟩

/-- A circle of unit radius about the arc in the straight tail. -/
def tailCircle : C(Circle, SliceExterior k) :=
  ⟨fun z => s.point s.d 1 z one_pos (s.outside_of_axial s.hr _), by
    apply Continuous.subtype_mk; fun_prop⟩

private def moveAxially : s.normalCircle.Homotopy s.moved where
  toFun p := s.point (p.1.val * s.d) s.d p.2 s.hd (s.outside_of_radial _ _)
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  map_zero_left z := by
    apply Subtype.ext
    change ((0 : unitInterval).val * s.d,s.d • (z:ℂ)) = (0,s.d • (z:ℂ))
    simp
  map_one_left z := by apply Subtype.ext; simp [point,moved]

private def shrinkRadially : s.moved.Homotopy s.tailCircle where
  toFun p := s.point s.d ((1-p.1.val)*s.d+p.1.val) p.2 (by
    have h := mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr (show 1 ≤ s.d by
      dsimp [d]; linarith [s.large]))
    linarith) (s.outside_of_axial s.hr _)
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  map_zero_left z := by apply Subtype.ext; simp [point,moved]
  map_one_left z := by apply Subtype.ext; simp [point,tailCircle]

/-- Explicit free homotopy in the knotted slice. Its track at the angle 1 is
the basing path between the two displayed meridians. -/
def toTail : s.normalCircle.Homotopy s.tailCircle := s.moveAxially.trans s.shrinkRadially

/-- Follow one positive turn in the complex circle. -/
def turn : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

open OAI.AlgebraicTopology.VanKampen RimIncidence

/-- The winding convention in the pushout takes the displayed parameterized
counterclockwise turn to the integer +1. -/
theorem winding_turn :
    winding (1 : Circle) (toLoop (.mk turn)) = Multiplicative.ofAdd (1 : ℤ) := by
  let γ := turn.map angleEquiv.symm.continuous
  let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : (fun x : ℝ => (x : AddCircle (1 : ℝ))) ∘ f = γ := by
    funext t
    apply angleEquiv.injective
    change angleEquiv ((t.val : ℝ) : AddCircle (1 : ℝ)) = angleEquiv (angleEquiv.symm (turn t))
    rw [Homeomorph.apply_symm_apply]
    simp [angleEquiv, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, turn]
  have := AddCircle.windingNumber_eq_div γ f he
  change AddCircle.windingNumber (.of (.mk γ)) = 1
  exact_mod_cast (show (AddCircle.windingNumber (.of (.mk γ)) : ℝ) = 1 by
    simpa [f] using this)

/-- The element named by the right edge is precisely the class of this
oriented parametrized loop in the actual slice complement. -/
theorem normalCircle_meridian :
    meridian s.normalCircle 1 = toLoop (.mk (turn.map s.normalCircle.continuous)) := by
  unfold meridian
  rw [← winding_turn, MulEquiv.symm_apply_apply]
  rfl

/-- Sliding the basing point along the homotopy interchanges the based normal
and tail circles. The explicit order is traversal order. -/
theorem normal_to_tail_based :
    ((turn.map s.normalCircle.continuous).trans (s.toTail.evalAt 1)).Homotopic
      ((s.toTail.evalAt 1).trans (turn.map s.tailCircle.continuous)) :=
  Path.Homotopic.map_trans_evalAt s.toTail turn

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)

/-- Include the slice at the external angle 1 in the open complement. -/
def includeSlice : C(SliceExterior k, OpenComplement (c.replaceMap k)) :=
  ⟨fun z => (c.insideHomeomorph k (1,z)).val,
    continuous_subtype_val.comp ((c.insideHomeomorph k).continuous.comp
      (continuous_const.prodMk continuous_id))⟩

private def angleChart : C(ℝ,Circle) :=
  ⟨fun t => Circle.exp (Real.arctan t), Circle.exp.continuous.comp Real.continuous_arctan⟩

private def longitudinal (u : ℝ) := s.radius + Real.exp u

private theorem longitudinal_gt (u : ℝ) : s.radius < s.longitudinal u :=
  lt_add_of_pos_right _ (Real.exp_pos _)

/-- Surface chart on the tail: increasing circle angle, then increasing arc
parameter. -/
def tailSurfaceChart : C(Fin 2 → ℝ, F.surface.carrier) :=
  ⟨fun a => c.annulus.invFun (angleChart (a 0),s.longitudinal (a 1)), by
    have hd : Continuous c.annulus.invFun := continuousOn_univ.mp
      (c.annulus_onto ▸ c.annulus.contMDiffOn_invFun.continuousOn)
    apply hd.comp
    exact (angleChart.continuous.comp (continuous_apply _)).prodMk
      (continuous_const.add (Real.continuous_exp.comp (continuous_apply _)))⟩

/-- Ambient chart in the tangent-first convention: the final coordinates are
the real and imaginary parts in the complex normal plane. -/
def tailAmbientChart : C(Fin 4 → ℝ, X.carrier) :=
  ⟨fun a => c.block (angleChart (a (Fin.castAdd 2 (0 : Fin 2))), s.longitudinal (a (Fin.castAdd 2 (1 : Fin 2))),
    Complex.equivRealProdCLM.symm (a (Fin.natAdd 2 (0 : Fin 2)),a (Fin.natAdd 2 (1 : Fin 2)))), by
    have hc : Continuous c.block := continuousOn_univ.mp (c.block_full ▸ c.block.contMDiffOn_toFun.continuousOn)
    apply hc.comp
    exact (angleChart.continuous.comp (continuous_apply _)).prodMk
      ((continuous_const.add (Real.continuous_exp.comp (continuous_apply _))).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))))⟩

private theorem tailChart_append (a b : Fin 2 → ℝ) :
    s.tailAmbientChart c (Fin.append a b) =
      c.block (angleChart (a 0),s.longitudinal (a 1),Complex.equivRealProdCLM.symm (b 0,b 1)) := by
  rfl

theorem tail_tangent (a : Fin 2 → ℝ) :
    s.tailAmbientChart c (Fin.append a (0 : Fin 2 → ℝ)) =
      c.replaceMap k (s.tailSurfaceChart c a) := by
  let v : Annulus := (angleChart (a 0),s.longitudinal (a 1))
  have hs := c.annulus.map_target (c.annulus_target v)
  change _ = c.replaceMap k (c.annulus.toPartialEquiv.symm v)
  rw [s.tailChart_append c, c.replace_on k hs, c.annulus.right_inv (c.annulus_target v)]
  have ht : 1 ≤ |s.longitudinal (a 1)| :=
    s.large.trans ((s.longitudinal_gt _).le.trans (le_abs_self _))
  rw [k.annulus_agrees (a := v) ht]
  simp [v, annulusMap, straight, Complex.equivRealProdCLM_symm_apply]

theorem tail_plane (a b : Fin 2 → ℝ) :
    s.tailAmbientChart c (Fin.append a b) ∈ range (c.replaceMap k) ↔ b = 0 := by
  rw [s.tailChart_append c, c.replace_mem_range_iff k]
  let z := Complex.equivRealProdCLM.symm (b 0, b 1)
  have h := k.off_axis_iff s.large s.bounded (s.outside_of_axial (s.longitudinal_gt (a 1)) z)
  change (s.longitudinal (a 1), z) ∈ range k.arc ↔ b = 0
  constructor
  · intro hm
    have hz : z = 0 := by by_contra he; exact h.mpr he hm
    have hp : (b 0, b 1) = (0 : ℝ × ℝ) := by
      apply Complex.equivRealProdCLM.symm.injective; rw [map_zero]; exact hz
    funext i
    fin_cases i
    · exact congrArg (fun p : ℝ × ℝ => p.1) hp
    · exact congrArg (fun p : ℝ × ℝ => p.2) hp
  · rintro rfl
    by_contra hn
    apply h.mp hn
    simp [z]

/-- A geometric positive meridian of the replacement whenever these explicit
charts carry the two given orientations. -/
theorem tail_positive (hs : PositiveChart F.surface.orientation (s.tailSurfaceChart c))
    (hx : PositiveChart X.orientation (s.tailAmbientChart c)) :
    IsPositiveMeridian (c.replaceMap k) F.surface.orientation X.orientation
      (((includeSlice (k := k) c).comp s.tailCircle).comp turn.toContinuousMap) := by
  refine ⟨s.tailSurfaceChart c,s.tailAmbientChart c,hs,hx,s.tail_tangent c,s.tail_plane c,?_⟩
  intro t
  rw [s.tailChart_append c]
  apply congrArg c.block.toFun
  apply Prod.ext
  · change (1:Circle) = angleChart 0
    simp [angleChart]
  · apply Prod.ext
    · change s.d = s.longitudinal 0
      simp [d,longitudinal]
    · change 1 • ((Circle.exp (2 * Real.pi * (t:ℝ)):Circle):ℂ) =
        Complex.equivRealProdCLM.symm (Real.cos _,Real.sin _)
      simp [Complex.equivRealProdCLM_symm_apply,Complex.exp_mul_I]

end Cutoff
end EmbeddedSurfaces.Geometry.Rim
