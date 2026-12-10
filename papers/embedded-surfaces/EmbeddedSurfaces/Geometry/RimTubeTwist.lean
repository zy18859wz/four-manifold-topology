import EmbeddedSurfaces.Geometry.RimFraming
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth rotations of complete tubular coordinates, supported away from both
ends in the longitudinal parameter. -/
noncomputable section
open Set ContinuousMap Manifold
open scoped ContDiff Manifold unitInterval
namespace EmbeddedSurfaces.Geometry.Rim
open OAI.AlgebraicTopology.VanKampen RimIncidence
namespace FramedTube
variable {k : LongArc} {s : Cutoff k}

private def phase (n : ℤ) (u : ℝ) : Circle :=
  Circle.exp ((2*Real.pi)*((n:ℝ)*Real.smoothTransition ((u+1)/2)))

private theorem phase_negative (n : ℤ) (u : ℝ) : phase (-n) u = (phase n u)⁻¹ := by
  simp [phase]

private theorem phase_ends (n : ℤ) {u : ℝ} (hu : 1 ≤ |u|) : phase n u = 1 := by
  rcases le_abs.mp hu with hp | hm
  · rw [phase, Real.smoothTransition.one_of_one_le (by linarith)]
    simp [Circle.exp_two_pi_mul_int]
  · rw [phase, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp

private def rotate (n : ℤ) (x : Slice) : Slice := (x.1,(phase n x.1 : ℂ) * x.2)

private theorem undo (n : ℤ) (x : Slice) : rotate (-n) (rotate n x) = x := by
  obtain ⟨u,z⟩ := x
  apply Prod.ext
  · rfl
  · change (phase (-n) u : ℂ) * ((phase n u : ℂ) * z) = z
    rw [phase_negative, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

private theorem rotate_smooth (n : ℤ) : ContDiff ℝ ∞ (rotate n) := by
  have smooth : ContDiff ℝ ∞ (fun x : Slice => Real.smoothTransition ((x.1+1)/2)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  apply contDiff_fst.prodMk
  change ContDiff ℝ ∞ (fun x : Slice => Complex.exp (↑((2*Real.pi)*((n:ℝ)*Real.smoothTransition ((x.1+1)/2))) * Complex.I) * x.2)
  have ofReal : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

/-- Rotate all normal disks n times while traversing the tube and preserve
each point on each straight end. The inverse rotates by -n. -/
def rotation (n : ℤ) : Slice ≃ₘ⟮sliceModel,sliceModel⟯ Slice where
  toFun := rotate n
  invFun := rotate (-n)
  left_inv := undo n
  right_inv x := by simpa only [neg_neg] using undo (-n) x
  contMDiff_toFun := (rotate_smooth n).contMDiff
  contMDiff_invFun := (rotate_smooth (-n)).contMDiff

/-- A genuine new smooth tube, with the very same core and end conditions. -/
def twist (T : FramedTube s) (n : ℤ) : FramedTube s where
  tube := (rotation n).toPartialDiffeomorph.trans T.tube
  domain := by
    ext x
    change (_ ∈ univ ∧ rotate n x ∈ T.tube.source) ↔ _
    rw [T.domain]
    simp [rotate, Metric.mem_ball]
  center := by
    intro u
    change T.tube (u, (phase n u : ℂ) * 0) = _
    simpa using T.center u
  ends := by
    intro u hu z hz
    have hu' : 1 ≤ |u| := (s.large.trans s.hr.le).trans hu
    change T.tube (u,(phase n u : ℂ)*z) = _
    simpa [phase_ends n hu'] using T.ends u hu z hz

private def line (s : Cutoff k) (t : I) := (1-t.val)*(-s.d)+t.val*s.d

private def schedule (s : Cutoff k) : C(I,I) where
  toFun t := ⟨Real.smoothTransition ((line s t+1)/2), Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Real.smoothTransition.continuous.comp
    dsimp [line]; fun_prop

private theorem sched_zero (s : Cutoff k) : schedule s 0 = 0 := by
  apply Subtype.ext
  apply Real.smoothTransition.zero_of_nonpos
  simp [line]
  linarith [s.large,s.hr]

private theorem sched_one (s : Cutoff k) : schedule s 1 = 1 := by
  apply Subtype.ext
  apply Real.smoothTransition.one_of_one_le
  simp [line]
  linarith [s.large,s.hr]

private def anglePath (s : Cutoff k) (n : ℤ) :=
  (Cutoff.turns n).reparam (schedule s) (schedule s).continuous (sched_zero s) (sched_one s)

private theorem anglePath_winding (s : Cutoff k) (n : ℤ) :
    winding (1 : Circle) (toLoop (.mk (anglePath s n))) = .ofAdd n := by
  have he : Path.Homotopic.Quotient.mk (Cutoff.turns n) = .mk (anglePath s n) :=
    Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.reparam _ _ _ _ _⟩
  rw [← he,Cutoff.winding_turns]

/-- Changing the complete tube multiplies its constant-angle longitude by
the specified positive meridian power. -/
theorem twist_longitude (T : FramedTube s) (n : ℤ) :
    (T.twist n).constantLongitude 1 =
      T.constantLongitude 1 * meridian (endCircle s) 1 ^ n := by
  have hp : (T.twist n).newCrossing 1 = diagonalPath T.sweepNew (anglePath s n) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change T.tube (line s t,(phase n (line s t):ℂ)*(↑(1:Circle) : ℂ)) = T.tube (line s t, (phase n (line s t) : ℂ))
    simp
  change toLoop (.mk ((oldCrossing (s := s) 1).symm.trans ((T.twist n).newCrossing 1))) = _
  rw [hp]
  change T.twistedLongitude (anglePath s n) = _
  rw [T.twisting_formula, anglePath_winding]
  rfl

/-- Normalize an arbitrary initial smooth tube by a single explicit smooth
change of coordinates, given the positive meridional character. -/
def normalizedTube (T : FramedTube s) (χ : Loops (Cutoff.SliceExterior k) (endCircle s 1) →* Zc) :
    FramedTube s := T.twist (T.zeroTwist χ)

theorem normalized_longitude (T : FramedTube s) (χ : Loops (Cutoff.SliceExterior k) (endCircle s 1) →* Zc)
    (hm : χ (meridian (endCircle s) 1) = .ofAdd 1) :
    χ ((T.normalizedTube χ).constantLongitude 1) = 1 := by
  change χ ((T.twist (T.zeroTwist χ)).constantLongitude 1) = 1
  rw [T.twist_longitude, ← T.twist_by_integer]
  exact (T.zeroTwist_unique χ hm _).mpr rfl

end FramedTube
end EmbeddedSurfaces.Geometry.Rim
