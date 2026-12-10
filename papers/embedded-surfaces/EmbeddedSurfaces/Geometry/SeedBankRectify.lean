import EmbeddedSurfaces.Geometry.SeedCubeRows
import EmbeddedSurfaces.Geometry.SeedFaceSquare

/-! Square all the disjoint circular disk marks in one fixed planar chart. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.BankRectify
open ProductMarking

private def center (k : ℕ) : ℂ := position k
private def one (k : ℕ) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.addLeft (-(center k))).trans FaceSquare.flat).trans (Homeomorph.addLeft (center k))

private theorem one_at (k : ℕ) (w : ℂ) : one k (center k+w)=center k+FaceSquare.flat w := by
  change center k+FaceSquare.flat (-center k+(center k+w))=_
  rw [neg_add_cancel_left]
private theorem one_far (k : ℕ) {z : ℂ} (h : 3≤‖z-center k‖) : one k z=z := by
  change center k+FaceSquare.flat (-center k+z)=z
  have e : -center k+z=z-center k := by abel
  rw [e,FaceSquare.flat_fixed h]; abel

private def sequence : ℕ → ℂ ≃ₜ ℂ
  | 0 => Homeomorph.refl _
  | n+1 => (sequence n).trans (one n)

private theorem no_support (n : ℕ) (z : ℂ) (h : ∀ k<n, 3≤‖z-center k‖) : sequence n z=z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change one n (sequence n z)=z
    rw [ih (fun j hj => h j (by omega)),one_far n (h n (by omega))]

private theorem far {j k : ℕ} (ne : j≠k) {w : ℂ} (hw : ‖w‖≤2) : 3≤‖center k+w-center j‖ := by
  have big : 10≤‖center k-center j‖ := by
    change (10:ℝ)≤‖(position k:ℂ)-(position j:ℂ)‖
    have eqn : (position k:ℂ)-(position j:ℂ)=Complex.ofReal ((position k:ℝ)-(position j:ℝ)) := by simp
    rw [eqn,Complex.norm_real,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne ne with h|h
    · have H : (position j:ℝ)+10≤position k := by exact_mod_cast position_gap h
      exact (show 10≤(position k:ℝ)-position j by linarith).trans (le_abs_self _)
    · have H : (position k:ℝ)+10≤position j := by exact_mod_cast position_gap h
      exact (show 10≤ -((position k:ℝ)-position j) by linarith).trans (neg_le_abs _)
  have eqn : center k-center j=(center k+w-center j)-w := by abel
  rw [eqn] at big; linarith [norm_sub_le (center k+w-center j) w]

private theorem local_rule {n k : ℕ} (hk : k<n) (w : ℂ) (hw : ‖w‖≤1) :
    sequence n (center k+w)=center k+FaceSquare.flat w := by
  induction n with
  | zero => omega
  | succ n ih =>
    change one n (sequence n (center k+w))=_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|h
    · rw [ih h,one_far n (far (by omega) (FaceSquare.flat_unit_bound hw))]
    · subst k; rw [no_support n (center n+w) (fun j hj => far (by omega) (by linarith)),one_at]

def rectify (g : ℕ) : ℂ ≃ₜ ℂ := sequence (2*g)

theorem rectify_slot {g k : ℕ} (hk : k<2*g) (w : ℂ) (hw : ‖w‖≤1) :
    rectify g ((position k:ℂ)+w)=(position k:ℂ)+FaceSquare.flat w := local_rule hk w hw

theorem rectify_fixed (g : ℕ) (z : ℂ) (hz : z∉CubeRows.box g) : rectify g z=z := by
  apply no_support
  intro k hk
  by_contra! h
  apply hz
  have a := (Complex.abs_re_le_norm (z-center k)).trans_lt h
  have b := (Complex.abs_im_le_norm (z-center k)).trans_lt h
  have hC : (center k).re=(position k:ℝ) := by simp [center]
  rw [Complex.sub_re,hC] at a
  have hb : |z.im|<3 := by simpa [center] using b
  have lower : 3≤position k := by unfold position; omega
  have upper : position k+3≤48*(g+1) := by unfold position; omega
  have l : (3:ℝ)≤position k := by exact_mod_cast lower
  have r : (position k:ℝ)+3≤48*((g:ℝ)+1) := by exact_mod_cast upper
  obtain ⟨x,y⟩ := abs_lt.mp a
  refine ⟨abs_le.mpr ⟨?_,?_⟩,by linarith⟩ <;> unfold radius <;> linarith [Nat.cast_nonneg g (α:=ℝ)]

end EmbeddedSurfaces.Geometry.Seed.BankRectify
#print axioms EmbeddedSurfaces.Geometry.Seed.BankRectify.rectify_slot
#print axioms EmbeddedSurfaces.Geometry.Seed.BankRectify.rectify_fixed
