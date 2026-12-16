module

public import Brunnian.Partner.Annulus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Translated and rescaled product balls

Every admissible affine chart is smooth with smooth inverse on its image.
Projection to the circle stays fixed along the explicit straight homotopy.
-/

@[expose] public section
noncomputable section

namespace Brunnian

open Set Function
open scoped ContDiff

theorem squareSum02 (x : V) : squareSum 0 2 x = x 0 ^ 2 + x 1 ^ 2 := by
  norm_num [squareSum, Fin.sum_univ_succ]

theorem squareSum25 (x : V) : squareSum 2 5 x = x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  norm_num [squareSum, Fin.sum_univ_succ]
  ring

theorem fiberBall_comp (c r d s : ℝ) :
    fiberBall c r ∘ fiberBall d s = fiberBall (c + r*d) (r*s) := by
  funext x i
  simp only [Function.comp_apply, fiberBall]
  split_ifs <;> ring

@[simp] theorem fiberBall_zero_one : fiberBall 0 1 = id := by
  funext x i
  simp [fiberBall]

theorem fiberBall_smooth (c r : ℝ) : ContDiff ℝ ∞ (fiberBall c r) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i.val < 2
  · simp [fiberBall, h]
    exact contDiff_apply ℝ _ i
  · simp only [fiberBall, h, ↓reduceIte]
    exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ _ i))

variable {c r : ℝ} {X Y : Region}

theorem fiberBall_inverse (hr : r ≠ 0) :
    LeftInverse (fiberBall (-c / r) r⁻¹) (fiberBall c r) := by
  have eq : fiberBall (-c/r) r⁻¹ ∘ fiberBall c r = id := by
    rw [fiberBall_comp, inv_mul_cancel₀ hr, show -c/r + r⁻¹ * c = 0 by field_simp; ring,
      fiberBall_zero_one]
  exact fun x => congrFun eq x

theorem fiberBall_emb (hr : r ≠ 0) (h : MapsTo (fiberBall c r) X Y) :
    IsEmb (fiberBall c r) X Y :=
  ⟨h, .of_contDiff (fiberBall_smooth _ _), _, fun _ _ => fiberBall_inverse hr _,
    .of_contDiff (fiberBall_smooth _ _)⟩

theorem ball_coord {x : V} (hx : x ∈ handle) : |x 2| ≤ 1 := by
  have h := hx.2.2
  rw [squareSum25] at h
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x 3), sq_nonneg (x 4)]

theorem fiberBall_bound (hr : 0 ≤ r) (c : ℝ) {x : V} (hx : x ∈ handle) :
    squareSum 2 5 (fiberBall c r x) ≤ (|c| + r) ^ 2 := by
  have hcx : c * x 2 ≤ |c| := calc
    _ ≤ |c * x 2| := le_abs_self _
    _ = |c| * |x 2| := abs_mul _ _
    _ ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) (ball_coord hx)
  calc
    _ = c ^ 2 + 2*r*(c*x 2) + r ^ 2 * squareSum 2 5 x := by
      rw [squareSum25, squareSum25]
      norm_num [fiberBall]
      ring
    _ ≤ c ^ 2 + 2*r*|c| + r ^ 2 * 1 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcx (by positivity)))
        (mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg _))
    _ = (|c| + r) ^ 2 := by rw [add_sq, sq_abs]; ring

theorem fiberBall_maps (hr : 0 ≤ r) (h : |c| + r ≤ 1) :
    MapsTo (fiberBall c r) handle handle := by
  intro x hx
  refine ⟨?_, ?_, (fiberBall_bound hr c hx).trans ?_⟩
  · intro i hi
    simp [fiberBall, show ¬ i.val < 2 by omega, show i.val ≠ 2 by omega, hx.1 i hi]
  · rw [squareSum02]
    have he := hx.2.1
    rw [squareSum02] at he
    exact he
  · simpa using (sq_le_sq₀ (by positivity : 0 ≤ |c| + r) zero_le_one).mpr h

theorem fiberBall_inside (std : HandleFacts) (hr : 0 < r) (h : |c| + r < 1) :
    IsEmb (fiberBall c r) handle (int4 handle) := by
  apply fiberBall_emb hr.ne'
  intro x hx
  have hm := fiberBall_maps hr.le h.le hx
  by_contra hn
  have hs : fiberBall c r x ∈ seam := std.boundary ▸
    (show fiberBall c r x ∈ bd4 handle from ⟨hm, hn⟩)
  have he : squareSum 2 5 (fiberBall c r x) = 1 := hs.2.2
  have hsq : (|c| + r) ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ (by positivity : 0 ≤ |c| + r) zero_le_one).mpr h
  exact (lt_of_le_of_lt (fiberBall_bound hr.le c hx) hsq).ne he

theorem fiberBall_iso {H : Four} (hH : H.pts = handle) (i : Emb H H)
    (hi : i.f = fiberBall c r) (hr : 0 ≤ r) (h : |c| + r ≤ 1) :
    Bijective i.π := by
  have maps (t : unitInterval) (x : H.pts) :
      fiberBall ((1-t.val)*c) ((1-t.val)*r + t.val) x.val ∈ H.pts := by
    have ht : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
    refine hH.ge (fiberBall_maps (add_nonneg (mul_nonneg ht hr) t.property.1) ?_ (hH.le x.property))
    rw [abs_mul, abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left h ht]
  apply Partner.iso_of_homotopic_id i
  refine ⟨⟨⟨fun z => ⟨_, maps z.1 z.2⟩, ?_⟩, ?_, ?_⟩⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    have hcoord : Continuous (fun a : unitInterval × H.pts => a.2.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    by_cases hj : j.val < 2
    · simpa [fiberBall, hj] using hcoord
    · by_cases ht : j.val = 2 <;> simp [fiberBall, hj, ht] <;> fun_prop
  · intro x
    apply Subtype.ext
    change fiberBall ((1-(0 : ℝ))*c) ((1-0)*r+0) x.val = i.f x.val
    simp [hi]
  · intro x
    apply Subtype.ext
    change fiberBall ((1-(1 : ℝ))*c) ((1-1)*r+1) x.val = x.val
    simp

theorem leftHole_emb (std : HandleFacts) : IsEmb leftHole handle (int4 handle) :=
  fiberBall_inside std (by norm_num) (by norm_num)

theorem rightHole_emb (std : HandleFacts) : IsEmb rightHole handle (int4 handle) :=
  fiberBall_inside std (by norm_num) (by norm_num)

theorem leftHole_injective : Injective leftHole :=
  (fiberBall_inverse (c := -(1/2)) (r := 1/4) (by norm_num)).injective

theorem rightHole_injective : Injective rightHole :=
  (fiberBall_inverse (c := 1/2) (r := 1/4) (by norm_num)).injective

theorem holes_disjoint : Disjoint (leftHole '' handle) (rightHole '' handle) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
  have h := congrFun eq 2
  norm_num [leftHole, rightHole, fiberBall] at h
  linarith [(abs_le.mp (ball_coord hx)).2, (abs_le.mp (ball_coord hy)).1]

end Brunnian

