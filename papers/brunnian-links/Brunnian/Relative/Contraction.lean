module

public import Brunnian.Relative.Fold
public import Brunnian.Relative.Systems

/-!
# A homotopy in the lower half of the standard complement

At fixed first two coordinates, the lower hemisphere is a graph over
the last two coordinates. A straight homotopy in those coordinates
ends in the equator. It stays off every retained disk, even when the
fiber radius vanishes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo ContinuousMap

def fiberRadius (x : V) := √(1 - (x 0 ^ 2 + x 1 ^ 2))

def horizontal (s : ℝ) (x : V) := (1-s) * fiberRadius x + s * x 3

def vertical (s : ℝ) (x : V) :=
  -√(fiberRadius x ^ 2 - (horizontal s x ^ 2 + (s * x 4)^2))

def bend (s : ℝ) (x : V) := pt (x 0) (x 1) (vertical s x) (horizontal s x) (s * x 4)

variable {x : V} {s : ℝ}

theorem sphere_eq (hx : x ∈ sphere 4) :
    x 0 ^ 2 + x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) = 1 := by
  have he := Round.sum hx
  rwa [Round.u, Round.v, squareSum02, squareSum25] at he

theorem fiberRadius_sq (hx : x ∈ sphere 4) :
    fiberRadius x ^ 2 = x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  have he : 1 - (x 0 ^ 2 + x 1 ^ 2) = x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
    linarith [sphere_eq hx]
  rw [fiberRadius, he, Real.sq_sqrt (by positivity)]

theorem bend_bound (hs : s ∈ Times) (hx : x ∈ sphere 4) :
    0 ≤ fiberRadius x ^ 2 - (horizontal s x ^ 2 + (s * x 4)^2) := by
  calc
    _ = s * (fiberRadius x ^ 2 - (x 3 ^ 2 + x 4 ^ 2)) +
      (s * (1-s)) * ((x 3 - fiberRadius x)^2 + x 4 ^ 2) := by unfold horizontal; ring
    _ ≥ 0 := add_nonneg
      (mul_nonneg hs.1 (by rw [fiberRadius_sq hx]; nlinarith [sq_nonneg (x 2)]))
      (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (by positivity))

theorem bend_sphere (hs : s ∈ Times) (hx : x ∈ sphere 4) : bend s x ∈ sphere 4 := by
  refine ⟨pt_plane _ _ _ _ _, ?_⟩
  change squareSum 0 5 (bend s x) = 1
  rw [bend, sq5, vertical, neg_sq, Real.sq_sqrt (bend_bound hs hx), fiberRadius_sq hx]
  linarith [sphere_eq hx]

theorem bend_minus (hs : s ∈ Times) (hx : x ∈ sphere 4) : bend s x ∈ minus :=
  minus_iff.mpr ⟨bend_sphere hs hx, neg_nonpos.mpr (Real.sqrt_nonneg _)⟩

theorem bend_zero (hx : x ∈ sphere 4) : bend 0 x ∈ equator := by
  refine equator_iff.mpr ⟨bend_sphere (left_mem_Icc.mpr zero_le_one) hx, ?_⟩
  change vertical 0 x = 0
  simp [vertical, horizontal]

theorem bend_one (hx : x ∈ minus) : bend 1 x = x := by
  have he : vertical 1 x = x 2 := by
    rw [vertical, fiberRadius_sq hx.1]
    have h : x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 - (horizontal 1 x ^ 2 + (1 * x 4) ^ 2) =
        x 2 ^ 2 := by unfold horizontal; ring
    rw [h, Real.sqrt_sq_eq_abs, abs_of_nonpos (minus_iff.mp hx).2, neg_neg]
  rw [bend, he, show horizontal 1 x = x 3 by simp [horizontal], one_mul]
  exact unpack hx.1.1

theorem bend_continuous : Continuous (fun z : ℝ × V => bend z.1 z.2) := by
  have hf : Continuous fiberRadius := by unfold fiberRadius; fun_prop
  have ht : Continuous (fun z : ℝ × V => horizontal z.1 z.2) := by
    unfold horizontal; fun_prop
  have hv : Continuous (fun z : ℝ × V => vertical z.1 z.2) := by
    unfold vertical; fun_prop
  apply continuous_pi
  intro j
  unfold bend pt
  split_ifs <;> fun_prop

def omitted {ι : Type} (t : ι → ℝ) : Region := ⋃ i, slice (t i)

variable {ι : Type} {t : ι → ℝ}

theorem off_slices (h : x ∉ omitted t) (hx : x ∈ sphere 4)
    {y : V} (h0 : y 0 = x 0) (h1 : y 1 = x 1) : y ∉ omitted t := by
  intro hy
  obtain ⟨i, _, hi, hi'⟩ := mem_iUnion.mp hy
  exact h (mem_iUnion.mpr ⟨i, hx, h0.symm.trans hi, h1.symm.trans hi'⟩)

theorem bend_in (hs : s ∈ Times) (hx : x ∈ minus \ omitted t) :
    bend s x ∈ minus \ omitted t :=
  ⟨bend_minus hs hx.1.1, off_slices hx.2 hx.1.1 rfl rfl⟩

theorem mirror_in (hx : x ∈ minus \ omitted t) : mirror x ∈ plus \ omitted t :=
  ⟨mirror_minus hx.1, off_slices hx.2 hx.1.1 rfl rfl⟩

theorem lower_surj {D : Body 3} {A : Four}
    (hA : A.pts = minus \ omitted t) (hD : D.pts = equator \ omitted t)
    (i : Emb D A) (hi : i.f = id) : Surjective i.π := by
  have hm : MapsTo (bend 0) A.pts D.pts := by
    rw [hA,hD]
    exact fun _ hx => ⟨bend_zero hx.1.1, off_slices hx.2 hx.1.1 rfl rfl⟩
  have hc : ContinuousOn (bend 0) A.pts :=
    (bend_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  apply boundary_surj i hi hc hm
  intro F he
  have maps (s : unitInterval) (x : A.pts) : bend s.val x.val ∈ A.pts :=
    hA.ge (bend_in s.property (hA.le x.property))
  refine ⟨⟨⟨fun z => ⟨_,maps z.1 z.2⟩,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    have hj : Continuous (fun z : unitInterval × A.pts => (z.1.val, z.2.val)) := by fun_prop
    have hh := bend_continuous.comp hj
    simp only [Function.comp_def] at hh
    exact hh
  · exact fun x => Subtype.ext (he x).symm
  · exact fun x => Subtype.ext (bend_one (hA.le x.property).1)

end Brunnian.Relative

