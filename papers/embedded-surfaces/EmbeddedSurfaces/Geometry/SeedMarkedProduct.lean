import EmbeddedSurfaces.Geometry.SeedMarkedCube
import EmbeddedSurfaces.Geometry.SeedBankRectify
import EmbeddedSurfaces.Geometry.SeedBankPermutation

/-! Pointwise disk-marked product structure of the polynomial handlebody.
No input identification of either the ball or the handlebody is required. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.ProductMarking
open HeightBall
private def bankMap (g : ℕ) : ℂ ≃ₜ ℂ := (BankPermutation.permute g).trans (BankRectify.rectify g)
private theorem bankFixes (g : ℕ) (x : ℂ) (hx : x ∉ CubeRows.box g) : bankMap g x=x := by
  change BankRectify.rectify g (BankPermutation.permute g x)=x
  rw [BankPermutation.permute_outside g x hx,BankRectify.rectify_fixed g x hx]

private def wire (b : Bool) (w : closedDisk) : ℂ := ⟨if b then w.val.1 else -w.val.1,w.val.2⟩
private theorem wire_norm (b : Bool) (w : closedDisk) : ‖wire b w‖≤1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h : w.val.1^2+w.val.2^2 ≤ 1 := w.property
  cases b <;> simp [wire] <;> nlinarith only [h]

private theorem row_disk {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    CubeRows.row g (CutBall.straighten g (CutBall.diskOnBall i b w)) =
      (BankPermutation.oldCenter i b : ℂ) + wire b w := by
  unfold CubeRows.row
  rw [CutBall.straighten_disk]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re]
    cases b <;> simp [CutBall.bankX,center,BankPermutation.oldCenter,wire]
    all_goals field_simp [(radius_pos g).ne'] <;> ring
  · simp [wire] <;> ring

private theorem bankMarks {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    bankMap g (CubeRows.row g (CutBall.straighten g (CutBall.diskOnBall i b w))) =
      ⟨(position (slot i b) : ℝ)+offset b (FaceSquare.parameter w).1,2*(FaceSquare.parameter w).2.val-1⟩ := by
  rw [row_disk]
  change BankRectify.rectify g (BankPermutation.permute g _) = _
  rw [BankPermutation.permute_bank i b _ (wire_norm b w),BankRectify.rectify_slot (slot_lt i b) _ (wire_norm b w)]
  cases b
  · rw [show wire false w = ⟨-w.val.1,w.val.2⟩ from rfl,FaceSquare.flat_neg]; apply Complex.ext <;> simp [offset]
  · rw [show wire true w = ⟨w.val.1,w.val.2⟩ from rfl,FaceSquare.flat_pos]; apply Complex.ext <;> simp [offset]

def cutMarking (g : ℕ) : Cube ≃ₜ Square × unitInterval := matchedCube g (bankMap g) (bankFixes g)

theorem cutMarking_disk {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    cutMarking g (CutBall.diskOnBall i b w) = (port i b (diskParameter w).1,(diskParameter w).2) :=
  matchedCube_disk _ _ bankMarks i b w

/-- Marked identification of the original solid with a thickened, explicitly
paired polygon. In both parity cases the same interval parameter is used
on the two copies of each original geometric disk. -/
def actual (g : ℕ) : body g ≃ₜ Page g × unitInterval :=
  descend g (cutMarking g) diskParameter cutMarking_disk

theorem actual_disk {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    actual g ⟨VerticalDisk.diskMap i w,VerticalDisk.in_body i w⟩ =
      (Quotient.mk _ (port i b (diskParameter w).1),(diskParameter w).2) := by
  have he : (⟨VerticalDisk.diskMap i w,VerticalDisk.in_body i w⟩ : body g) =
      CutBall.glue g (CutBall.diskOnBall i b w) := Subtype.ext (CutBall.glue_disk i b w).symm
  rw [he]
  change descend g _ _ _ _ = _
  rw [descend_glue,cutMarking_disk]

end EmbeddedSurfaces.Geometry.Seed.ProductMarking
#print axioms EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
#print axioms EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual_disk
