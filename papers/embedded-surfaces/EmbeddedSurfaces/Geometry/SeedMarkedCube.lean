import EmbeddedSurfaces.Geometry.SeedCubeRows
import EmbeddedSurfaces.Geometry.SeedCutBallAligned
import EmbeddedSurfaces.Geometry.SeedFaceSquare

/-! Reheight the straightened disk banks to the full interval factor.
The cut-ball isomorphism evaluates pointwise on both banks of each disk. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.ProductMarking
open HeightBall

private def cubeProduct : Cube ≃ₜ Square × unitInterval where
  toFun p := (⟨p.val.1,by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ((CubeRows.mem_cube ..).mp p.property).1⟩,
    ⟨(p.val.2+1)/2,by
      have hz := abs_le.mp ((CubeRows.mem_cube ..).mp p.property).2
      constructor <;> linarith [hz.1,hz.2]⟩)
  invFun p := ⟨(p.1.val,2*p.2.val-1),by
    rw [CubeRows.mem_cube]
    have h := p.1.property
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at h
    exact ⟨h,abs_le.mpr ⟨by linarith [p.2.property.1],by linarith [p.2.property.2]⟩⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by change 2*((p.val.2+1)/2)-1=_; ring))
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext (by change ((2*p.2.val-1)+1)/2=_; ring))
  continuous_toFun := by apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def diskParameter : closedDisk ≃ₜ unitInterval × unitInterval :=
  FaceSquare.parameter.trans (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl _))

/-- The signed position along the chosen page edge. -/
def offset (b : Bool) (s : unitInterval) : ℝ := if b then 2*s.val-1 else -(2*s.val-1)

def matchedCube (g : ℕ) (F : ℂ ≃ₜ ℂ) (fixes : ∀ z ∉ CubeRows.box g, F z=z) :
    Cube ≃ₜ Square × unitInterval :=
  (CutBall.straighten g).trans ((CubeRows.lift g F fixes).trans
    ((CubeRows.reheight 16 (by norm_num)).trans cubeProduct))

theorem matchedCube_disk {g : ℕ} (F : ℂ ≃ₜ ℂ) (fixes : ∀ z ∉ CubeRows.box g, F z=z)
    (marks : ∀ (i : Fin g) (b : Bool) (w : closedDisk),
      F (CubeRows.row g (CutBall.straighten g (CutBall.diskOnBall i b w))) =
        ⟨(position (slot i b) : ℝ)+offset b (FaceSquare.parameter w).1,2*(FaceSquare.parameter w).2.val-1⟩)
    (i : Fin g) (b : Bool) (w : closedDisk) :
    matchedCube g F fixes (CutBall.diskOnBall i b w) = (port i b (diskParameter w).1,(diskParameter w).2) := by
  let v := CutBall.straighten g (CutBall.diskOnBall i b w)
  let q := CubeRows.lift g F fixes v
  have h : CubeRows.row g q =
      ⟨(position (slot i b) : ℝ)+offset b (FaceSquare.parameter w).1,2*(FaceSquare.parameter w).2.val-1⟩ :=
    (CubeRows.lift_row g F fixes v).trans (marks i b w)
  have hx := congrArg Complex.re h
  have hz := congrArg Complex.im h
  change 16*radius g*q.val.1.1 = _ at hx
  change 16*q.val.2 = 2*(FaceSquare.parameter w).2.val-1 at hz
  have hy : q.val.1.2=1 := (CubeRows.lift_y ..).trans
    (congrArg (fun t : Plane × ℝ => t.1.2) (CutBall.straighten_disk i b w))
  have small : |16*q.val.2|≤1 := by
    rw [hz,abs_le]
    constructor <;> linarith [(FaceSquare.parameter w).2.property.1,(FaceSquare.parameter w).2.property.2]
  let V := CubeRows.reheight 16 (by norm_num) q
  have he := CubeRows.reheight_front 16 (by norm_num) q hy small
  change cubeProduct V = _
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext ?_)
  · have e : V.val.1.1=q.val.1.1 := by rw [show V.val = _ from he]
    change V.val.1.1 = _
    rw [e]
    cases b
    · change q.val.1.1=(((position (slot i false):ℝ)-1)+2*(1-(FaceSquare.parameter w).1.val))/(16*radius g)
      change 16*radius g*q.val.1.1=(position (slot i false) : ℝ) + -(2*(FaceSquare.parameter w).1.val-1) at hx
      apply (eq_div_iff (mul_pos (by norm_num : (0:ℝ)<16) (radius_pos g)).ne').mpr
      linarith only [hx]
    · change q.val.1.1=(((position (slot i true):ℝ)-1)+2*(1-(1-(FaceSquare.parameter w).1.val)))/(16*radius g)
      change 16*radius g*q.val.1.1=(position (slot i true) : ℝ) + (2*(FaceSquare.parameter w).1.val-1) at hx
      apply (eq_div_iff (mul_pos (by norm_num : (0:ℝ)<16) (radius_pos g)).ne').mpr
      linarith only [hx]
  · exact congrArg (fun t : Plane × ℝ => t.1.2) he
  · have k : V.val.2=16*q.val.2 := congrArg (fun t : Plane × ℝ => t.2) he
    change (V.val.2+1)/2 = (FaceSquare.parameter w).2.val
    linarith only [k,hz]

end EmbeddedSurfaces.Geometry.Seed.ProductMarking
