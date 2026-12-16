module

public import Brunnian.Bing.Disks
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Winding once around the coordinate circle

Pass between the coordinate circle, Mathlib's complex unit circle and
the additive circle of period 2π. The generator used below goes around
in the decreasing direction, consistently with the order of based arcs.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open CategoryTheory Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

def axis (t : ℝ) : V := pt (cos t) (sin t) 0 0 0

theorem axis_on (t : ℝ) : axis t ∈ sphere 1 := by
  refine ⟨pt_plane2 _ _,?_⟩
  rw [squareSum02]
  exact Real.cos_sq_add_sin_sq t

theorem smooth_axis : ContDiff ℝ ∞ axis := by apply smooth_code <;> fun_prop

theorem axis_handle (t : ℝ) : axis t ∈ handle := by
  refine ⟨pt_plane _ _ _ _ _,(axis_on t).2,?_⟩
  rw [squareSum25]
  norm_num [axis,pt]

theorem axis_fixed (t : ℝ) : Round.h (axis t) = axis t := by
  have hv : Round.v (axis t) = 0 := by rw [Round.v,squareSum25];norm_num [axis,pt]
  funext j
  by_cases hj : j.val < 2
  · simp [Round.h,Round.scale,hv,hj]
  · simp [Round.h,Round.scale,hj,(axis_on t).1 j (le_of_not_gt hj)]

theorem core_sub : sphere 1 ⊆ handle := by
  intro x hx
  refine ⟨fun j hj => hx.1 j (by omega),hx.2,?_⟩
  rw [squareSum25,hx.1 2 (by decide),hx.1 3 (by decide),hx.1 4 (by decide)]
  norm_num

def complexPoint (z : Circle) : ↥(sphere 1) := by
  refine ⟨pt (z : ℂ).re (z : ℂ).im 0 0 0,pt_plane2 _ _,?_⟩
  rw [squareSum02]
  change (z : ℂ).re^2 + (z : ℂ).im^2 = 1
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]

theorem complexPoint_bijective : Bijective complexPoint := by
  constructor
  · intro z w h
    apply Subtype.ext
    exact Complex.ext (congrArg (fun x : ↥(sphere 1) => x.val 0) h)
      (congrArg (fun x : ↥(sphere 1) => x.val 1) h)
  · intro x
    let z := Complex.mk (x.val 0) (x.val 1)
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def,Complex.normSq_apply,← sq,← sq]
      change √(x.val 0^2 + x.val 1^2) = 1
      rw [← squareSum02,x.property.2,Real.sqrt_one]
    exact ⟨⟨z,by change z ∈ Metric.sphere (0 : ℂ) 1; simpa using hz⟩,
      Subtype.ext (unpack2 x.property.1)⟩

theorem complexPoint_continuous : Continuous complexPoint := by
  have h : Continuous (fun z : Circle => pt (z : ℂ).re (z : ℂ).im 0 0 0) := by
    apply continuous_pi
    intro i
    simp only [pt]
    split_ifs <;> fun_prop
  exact h.subtype_mk _

def polar : AddCircle (2 * π) ≃ₜ ↥(sphere 1) :=
  AddCircle.homeomorphCircle'.trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ complexPoint_bijective)
      complexPoint_continuous)

theorem polar_coe (t : ℝ) : (polar t).val = axis t := by
  change pt (Circle.exp t : ℂ).re (Circle.exp t : ℂ).im 0 0 0 = axis t
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rfl

/-- A body with the prescribed basepoint. Its underlying smooth
structure uses only the usual coordinate circle model. -/
def basedCircle (model : ∃ C : Body 1, C.pts = sphere 1) (a : ℝ) : Body 1 where
  pts := sphere 1
  base := polar a
  pc := by obtain ⟨C,e⟩ := model;rw [← e];infer_instance
  manifold := by obtain ⟨C,e⟩ := model;rw [← e];exact C.manifold

abbrev period := 2 * π

/-- The image of the loop with winding number −1 under the coordinate
homeomorphism represents a generator, at any chosen starting angle. -/
theorem circle_generator (a : ℝ) :
    ∃ e : Zed ≃* FundamentalGroup ↥(sphere 1) (polar a),
      e zGen = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((AddCircle.zsmulLoop period a (-1)).map polar.continuous)) := by
  let _ : Fact (0 < period) := ⟨mul_pos (by norm_num) pi_pos⟩
  let h := FundamentalGroupoidFunctor.equivOfHomotopyEquiv polar.toHomotopyEquiv
  let u : FundamentalGroup (AddCircle period) a ≃* FundamentalGroup ↥(sphere 1) (polar a) :=
    h.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk (a : AddCircle period))
  let w := AddCircle.windingNumberIso (a : AddCircle period)
  let p : FundamentalGroup (AddCircle period) a :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop period a (-1)))
  have he : w p = (MulEquiv.inv Zed) zGen := AddCircle.windingNumber_zsmulLoop a (-1)
  refine ⟨((MulEquiv.inv Zed).trans w.symm).trans u,?_⟩
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,← he,w.symm_apply_apply]
  rfl

end Brunnian.Bing
