import EmbeddedSurfaces.Geometry.SeedCutBallInterior

/-! Face pairing in the actual opened coordinates. The two opposite banks
are affine intervals of opposite horizontal direction. The transverse
vertical coordinates agree at each common disk parameter. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
open Stretch

def openCoordinates (g : ℕ) : C(model g,Plane × ℝ) where
  toFun p := ((openEquiv g ((capEquiv g) (planarPoint p))).val,p.val.1.val.2.2)
  continuous_toFun := by
    apply Continuous.prodMk _ (by fun_prop)
    exact continuous_subtype_val.comp ((openEquiv g).continuous.comp ((capEquiv g).continuous.comp (planarPoint_continuous g)))

def bankX {g : ℕ} (i : Fin g) (b : Bool) (u : ℝ) :=
  if b then center i+(19+u)/16 else center i-(19+u)/16

def bankPoint {g : ℕ} (i : Fin g) (b : Bool) (u : ℝ) : Plane :=
  (bankX i b u,(3+u)/2)

theorem face_coordinates {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    openCoordinates g (face i b w) =
      (bankPoint i b w.val.1,VerticalDisk.width i * Real.sqrt (VerticalDisk.factor i w.val.1)*w.val.2) := by
  let u := w.val.1
  let z := (3+u)/2
  let codes := (face i b w).val.2
  have hh := w.property; change u^2+w.val.2^2≤1 at hh
  have hu : -1≤u := VerticalDisk.parameter_bound w.property
  have hU : u≤1 := by nlinarith [sq_nonneg (u-1),sq_nonneg w.val.2]
  have h1 : 1≤z := by dsimp [z]; linarith
  have h2 : z≤2 := by dsimp [z]; linarith
  have hi : near (center i) i := by simp [near]
  have hb : |singleShift (center i) (center i) z (codes i)|=outerWidth z := by
    have v := (face i b w).property i
    have hz : height z=1 := height_one h1
    have eb := face_bank i b w
    have val : Valid (center i) (center i) z (codes i) := by
      refine ⟨?_,by simp⟩; change |((face i b w).val.2 i:ℝ)|=height z; rw [eb,hz]; cases b <;> norm_num
    have de := image_dist h2 val
    have rz : root z=0 := by simp [root,hz]
    have dw := distance_root (zero_lt_one.trans_le h1)
    simpa [rz] using de.trans (by simpa [rz] using dw)
  have cnon : 0≤coeff z := by
    unfold coeff; rw [show root z=0 by simp [root,height_one h1],height_one h1,max_eq_right h1]
    positivity
  have e := face_bank i b w
  change (codes i:ℝ)=_ at e
  apply Prod.ext _ (by rfl)
  change (allShift (center i) (flattened g (center i) (VerticalDisk.ordinate i u)) codes,
      flattened g (center i) (VerticalDisk.ordinate i u))=bankPoint i b u
  rw [flatten_on_disk i u hu]
  change (allShift (center i) z codes,z)=_
  rw [allShift_single hi]
  apply Prod.ext _ (by rfl)
  change center i+singleShift (center i) (center i) z (codes i)=bankX i b u
  unfold singleShift at hb ⊢; rw [e] at hb ⊢
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,sub_self,abs_zero,sub_zero,max_eq_right (by norm_num : (0:ℝ)≤3/2),neg_one_mul,
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cnon) (by norm_num : (0:ℝ)≤3/2))] at hb ⊢
    unfold outerWidth z at hb; unfold bankX; simp only [Bool.false_eq_true,↓reduceIte]
    linarith only [hb]
  · simp only [↓reduceIte,sub_self,abs_zero,sub_zero,max_eq_right (by norm_num : (0:ℝ)≤3/2),one_mul,
      abs_of_nonneg (mul_nonneg cnon (by norm_num : (0:ℝ)≤3/2))] at hb ⊢
    unfold outerWidth z at hb; unfold bankX; simp only [↓reduceIte]
    linarith only [hb]

theorem bank_directions {g : ℕ} (i : Fin g) :
    StrictMono (bankX i true) ∧ StrictAnti (bankX i false) := by
  constructor <;> intro a b h <;> simp only [bankX,Bool.false_eq_true,↓reduceIte] <;> linarith

/-- Reflection of the ambient coordinate space, reversing the transverse
horizontal coordinate and fixing both the vertical coordinates. -/
def reflectBanks {g : ℕ} (i : Fin g) : (Plane × ℝ) ≃ₜ (Plane × ℝ) where
  toFun p := ((2*center i-p.1.1,p.1.2),p.2)
  invFun p := ((2*center i-p.1.1,p.1.2),p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The face identification is pointwise the restriction of this one
reflection in opened coordinates, including the full boundary circle. -/
theorem reflect_face {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    reflectBanks i (openCoordinates g (face i b w)) = openCoordinates g (face i (!b) w) := by
  rw [face_coordinates,face_coordinates]
  apply Prod.ext _ (by rfl); apply Prod.ext _ (by rfl)
  change 2*center i-bankX i b w.val.1=bankX i (!b) w.val.1
  cases b <;> simp [bankX] <;> ring

theorem disk_rim {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    (collapse g (face i b w)).val ∈ surface g ↔ w.val ∈ boundaryCircle :=
  VerticalDisk.meets_surface_iff i w

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.face_coordinates
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.bank_directions
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.reflect_face
