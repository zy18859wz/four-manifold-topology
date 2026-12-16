module

public import Brunnian.Relative.Quadratic

/-!
# Parallel disks as graphs in the hemisphere

The two fiber coordinates in the domain of a disk are scaled by a strictly
positive factor. The height is also rescaled by a positive constant, which
ensures neatness up to the equator throughout the deformation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Fibers

open Set Function KnotUnits Stereo

def sheet (δ : ℝ) (q : ℝ × ℝ) := {y ∈ plus |
    y 0 = q.1 * √(weight δ (norm2 q) (y 2)) ∧ y 1 = q.2 * √(weight δ (norm2 q) (y 2))}

def bend (δ : ℝ) (q : ℝ × ℝ) (x : V) :=
  let u := norm2 q
  let h := peak δ u * x 2
  pt (q.1 * √(weight δ u h)) (q.2 * √(weight δ u h)) h
    (x 0 * √(fiberSq δ u (x 2))) (x 1 * √(fiberSq δ u (x 2)))

def unbend (δ : ℝ) (q : ℝ × ℝ) (y : V) :=
  let u := norm2 q
  let t := y 2 / peak δ u
  pt (y 3 / √(fiberSq δ u t)) (y 4 / √(fiberSq δ u t)) t 0 0

variable {δ : ℝ} {q p : ℝ × ℝ} {x y : V}

theorem sheet_norm (g : Good δ (norm2 q)) (h : y ∈ sheet δ q) :
    fstSq y = norm2 q * weight δ (norm2 q) (y 2) := by
  have hp := g.weight_pos (plus_iff.mp h.1).2
  change y 0 ^ 2 + y 1 ^ 2 = (q.1^2 + q.2^2) * _
  rw [h.2.1,h.2.2,mul_pow,mul_pow,Real.sq_sqrt hp.le,add_mul]

theorem separated (g : Good δ (norm2 q)) (f : Good δ (norm2 p)) (hne : q ≠ p) :
    Disjoint (sheet δ q) (sheet δ p) := by
  apply disjoint_left.mpr
  intro y h k
  have hp := (plus_iff.mp h.1).2
  have e := (sheet_norm g h).symm.trans (sheet_norm f k)
  rcases lt_trichotomy (norm2 q) (norm2 p) with hlt | he | hgt
  · exact (g.step f hlt hp).ne e
  · have eq := h.2
    rw [he] at eq
    have hn := (Real.sqrt_pos.mpr (f.weight_pos hp)).ne'
    exact hne (Prod.ext (mul_right_cancel₀ hn (eq.1.symm.trans k.2.1))
      (mul_right_cancel₀ hn (eq.2.symm.trans k.2.2)))
  · exact (f.step g hgt hp).ne e.symm

theorem bend_maps (g : Good δ (norm2 q)) : MapsTo (bend δ q) curved (sheet δ q) := by
  intro x hx
  have ht := hx.2
  have hp := mul_nonneg g.peak_pos.le ht
  have e : x 0^2 + x 1^2 = 1 - x 2^2 := by
    have ht' := hx.1.2
    rw [sq3] at ht'
    linarith
  refine ⟨plus_iff.mpr ⟨⟨pt_plane _ _ _ _ _,?_⟩,hp⟩,rfl,rfl⟩
  change squareSum 0 5 (bend δ q x) = 1
  unfold bend
  dsimp only
  rw [sq5,mul_pow,mul_pow, mul_pow (x 0),mul_pow (x 1),Real.sq_sqrt (g.weight_pos hp).le,
    Real.sq_sqrt (g.fiber_pos ht).le]
  have hg := g.gap ht
  have h := congrArg (fun z => fiberSq δ (norm2 q) (x 2) * z) e
  change q.1^2 * _ + q.2^2 * _ + _ = 1
  rw [← add_mul,← show norm2 q = q.1^2 + q.2^2 from rfl]
  linarith only [hg,h]

theorem inv_height (g : Good δ (norm2 q)) (hy : y ∈ sheet δ q) :
    0 ≤ y 2 / peak δ (norm2 q) :=
  div_nonneg (plus_iff.mp hy.1).2 g.peak_pos.le

theorem unbend_maps (g : Good δ (norm2 q)) : MapsTo (unbend δ q) (sheet δ q) curved := by
  intro y hy
  have ht := inv_height g hy
  have e := g.gap ht
  rw [mul_div_cancel₀ _ g.peak_pos.ne',← sheet_norm g hy] at e
  have eq : y 3^2 + y 4^2 = 1 - fstSq y - y 2^2 := by
    have hs := Round.sum hy.1.1
    rw [Round.u,Round.v,squareSum02,squareSum25] at hs
    change _ = 1 - (y 0^2 + y 1^2) - _
    linarith
  have h := g.fiber_pos ht
  refine ⟨⟨?_,?_⟩,ht⟩
  · intro i hi
    unfold unbend pt
    split_ifs <;> first | rfl | omega
  · change squareSum 0 3 (unbend δ q y) = 1
    rw [sq3]
    change (y 3 / _)^2 + (y 4 / _)^2 + (y 2 / _)^2 = 1
    rw [div_pow,div_pow,← add_div,eq,e,Real.sq_sqrt h.le,mul_div_cancel_left₀ _ h.ne']
    ring

theorem unbend_bend (g : Good δ (norm2 q)) : LeftInvOn (unbend δ q) (bend δ q) curved := by
  intro x hx
  have hp := (Real.sqrt_pos.mpr (g.fiber_pos hx.2)).ne'
  change pt (x 0 * _ / √(fiberSq _ _ (peak _ _ * x 2 / _)))
    (x 1 * _ / √(fiberSq _ _ (peak _ _ * x 2 / _))) (peak _ _ * x 2 / _) 0 0 = x
  rw [mul_div_cancel_left₀ _ g.peak_pos.ne',mul_div_cancel_right₀ _ hp,mul_div_cancel_right₀ _ hp]
  exact unpack3 hx.1.1

theorem bend_unbend (g : Good δ (norm2 q)) : LeftInvOn (bend δ q) (unbend δ q) (sheet δ q) := by
  intro y hy
  have hp := (Real.sqrt_pos.mpr (g.fiber_pos (inv_height g hy))).ne'
  change pt (q.1 * √(weight _ _ (peak _ _ * (y 2 / _))))
    (q.2 * √(weight _ _ (peak _ _ * (y 2 / _)))) (peak _ _ * (y 2 / _))
    (y 3 / _ * _) (y 4 / _ * _) = y
  rw [mul_div_cancel₀ _ g.peak_pos.ne',← hy.2.1,← hy.2.2,
    show unbend δ q y 2 = y 2 / peak δ (norm2 q) from rfl,
    div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hp]
  exact unpack hy.1.1.1

theorem varying_bend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {d p₁ p₂ : E → ℝ} {z : E → V}
    (hd : SmoothOn d S) (hp₁ : SmoothOn p₁ S) (hp₂ : SmoothOn p₂ S)
    (hz : SmoothOn z S) (hm : MapsTo z S curved)
    (hg : ∀ x ∈ S, Good (d x) (norm2 (p₁ x,p₂ x))) :
    SmoothOn (fun x => bend (d x) (p₁ x,p₂ x) (z x)) S := by
  have v : Vary S d (fun x => norm2 (p₁ x,p₂ x)) :=
    ⟨hd,(hp₁.pow 2).add (hp₂.pow 2),hg⟩
  have co (i : Fin 10) : SmoothOn (fun x => z x i) S := by
    have hv : SmoothOn (fun x : V => x i) curved := .of_contDiff (by fun_prop)
    exact hv.comp hz hm
  have h := v.sp.mul (co 2)
  have k := v.sw h (fun x hx => mul_nonneg (hg x hx).peak_pos.le (hm hx).2)
  have w := v.sy (co 2) (fun _ hx => (hm hx).2)
  exact SmoothOn.point (hp₁.mul k) (hp₂.mul k) h ((co 0).mul w) ((co 1).mul w)

theorem smooth_unbend (g : Good δ (norm2 q)) : SmoothOn (unbend δ q) (sheet δ q) := by
  have co (i : Fin 10) : SmoothOn (fun y => y i) (sheet δ q) := .of_contDiff (by fun_prop)
  have v : Vary (sheet δ q) (fun _ => δ) (fun _ => norm2 q) :=
    ⟨.const _,.const _,fun _ _ => g⟩
  have st := (co 2).div v.sp (fun _ _ => g.peak_pos)
  have w := v.sy st (fun _ hy => inv_height g hy)
  have hp := fun (y : V) (hy : y ∈ sheet δ q) =>
    Real.sqrt_pos.mpr (g.fiber_pos (inv_height g hy))
  exact SmoothOn.point ((co 3).div w hp) ((co 4).div w hp) st (.const 0) (.const 0)

theorem bend_diff (g : Good δ (norm2 q)) : IsDiff (bend δ q) curved (sheet δ q) := by
  have hs : SmoothOn (bend δ q) curved :=
    varying_bend (.const δ) (.const q.1) (.const q.2) (.id _) (mapsTo_id _) (fun _ _ => g)
  exact ⟨⟨bend_maps g,hs,unbend δ q,unbend_bend g,
    (smooth_unbend g).mono (bend_maps g).image_subset⟩,
    fun y hy => ⟨unbend δ q y,unbend_maps g hy,bend_unbend g hy⟩⟩

end Brunnian.Relative.Fibers
