module

public import Brunnian.Marked.Layout
public import Mathlib.Tactic.FinCases

/-!
# Existence of layouts and comparison with the binary coordinates

Iterating the negative chart on the positive one gives an infinite
sequence of mutually disjoint balls. Any finite number can be selected
by indexing the sequence injectively.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Packing KnotUnits.Stereo

def axis (c : ℝ) : V := fun i => if i = 0 then c else 0

theorem axis_plane (c : ℝ) : axis c ∈ plane 3 := by
  intro i hi
  exact ite_eq_right (show i ≠ 0 by omega)

theorem axis_bound {c r : ℝ} (hr : 0 ≤ r) {x : V} (hx : x ∈ disk 3) :
    squareSum 0 3 (affine (axis c) r x) ≤ (|c| + r)^2 := by
  have t := hx.2
  rw [sq3] at t
  have hx₀ : |x 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)],
    by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]⟩
  have hcx : c * x 0 ≤ |c| := calc
    _ ≤ |c * x 0| := le_abs_self _
    _ = |c| * |x 0| := abs_mul _ _
    _ ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) hx₀
  calc
    _ = c^2 + 2*r*(c*x 0) + r^2*squareSum 0 3 x := by
      rw [sq3,sq3]; norm_num [affine,axis]; ring
    _ ≤ c^2 + 2*r*|c| + r^2 * 1 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcx (by positivity)))
        (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _))
    _ = (|c| + r)^2 := by rw [add_sq,sq_abs]; ring

def axial (c r : ℝ) (hr : 0 < r) (h : |c| + r < 1) : Chart where
  center := axis c
  plane3 := axis_plane c
  scale := r
  positive := hr
  fits x hx := by
    apply inside_disk_iff.mpr
    refine ⟨fun i hi => ?_,lt_of_le_of_lt (axis_bound hr.le hx) ?_⟩
    · simp [affine,axis_plane c i hi,hx.1 i hi]
    · simpa using (sq_lt_sq₀ (show 0 ≤ |c| + r by positivity) zero_le_one).mpr h

theorem axial_tube (c r : ℝ) (hr : 0 < r) (h : |c| + r < 1) :
    (axial c r hr h).tube = fiberBall c r := by
  funext x i
  fin_cases i <;> norm_num [Chart.tube,change,pair,Chart.map,affine,axial,axis,
    left,Partner.selectPlane,right,fiberBall]

def negative := axial (-(1/2)) (1/4) (by norm_num) (by norm_num)
def positive := axial (1/2) (1/4) (by norm_num) (by norm_num)

theorem negative_tube : negative.tube = leftHole := axial_tube _ _ _ _
theorem positive_tube : positive.tube = rightHole := axial_tube _ _ _ _

theorem separate : Disjoint (negative.map '' disk 3) (positive.map '' disk 3) := by
  have p : axis 1 ∈ sphere 1 := by
    refine ⟨fun i hi => ite_eq_right (show i ≠ 0 by omega),?_⟩
    norm_num [axis,squareSum02]
  have a (c : Chart) (x : V) (hx : x ∈ c.map '' disk 3) :
      pair 2 (axis 1) x ∈ c.tube '' handle := by
    rw [c.tube_diff.image]
    exact ⟨by rw [fst_pair p.1]; exact p,by rw [snd_pair (c.to_plane hx) (by decide)]; exact hx⟩
  exact disjoint_left.mpr fun x h k =>
    disjoint_left.mp (show Disjoint (negative.tube '' handle) (positive.tube '' handle) by
      rw [negative_tube,positive_tube]; exact holes_disjoint) (a _ x h) (a _ x k)

def series : ℕ → Chart
  | 0 => positive
  | n+1 => negative.comp (series n)

theorem sub_negative (n : ℕ) :
    (series (n+1)).map '' disk 3 ⊆ negative.map '' disk 3 := by
  rw [series,Chart.comp_map,image_comp]
  exact image_mono ((series n).inner.trans inside_subset)

theorem series_disjoint : Pairwise fun n m =>
    Disjoint ((series n).map '' disk 3) ((series m).map '' disk 3) := by
  intro n
  induction n with
  | zero =>
    rintro (_ | m) h
    · exact (h rfl).elim
    exact separate.symm.mono_right (sub_negative m)
  | succ n ih =>
    rintro (_ | m) h
    · exact separate.mono_left (sub_negative n)
    rw [series,series,Chart.comp_map,Chart.comp_map,image_comp,image_comp]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have k := negative.emb.inj ((series m).inner hy).1 ((series n).inner hx).1 e
    exact disjoint_left.mp (ih (show n ≠ m by omega)) hx (k ▸ hy)

theorem layouts (ι : Type) [Finite ι] : Nonempty (Layout ι) := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let a : ι → ℕ := fun i => (e i).val
  have h : Injective a := Fin.val_injective.comp e.injective
  exact ⟨⟨series ∘ a,fun _ _ ne => series_disjoint (h.ne ne)⟩⟩

end Brunnian.Marked
