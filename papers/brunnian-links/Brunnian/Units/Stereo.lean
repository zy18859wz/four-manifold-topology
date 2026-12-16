module

public import Brunnian.Units.Paste
import Mathlib.Tactic.FinCases

/-!
# Stereographic coordinates for the twice-punctured sphere

The two closed hemispheres are actual smooth balls. Their charts agree
pointwise on the equatorial three-sphere. Normal coordinates 0 and 1
have the same positive scale on both sides, while the sign of coordinate
2 determines opposite disk orientations on the core.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits.Stereo
open Set Function
open scoped ContDiff

def pt (a b c d e : ℝ) : V := fun j =>
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c
  else if j.val = 3 then d else if j.val = 4 then e else 0

theorem pt_plane (a b c d e : ℝ) : pt a b c d e ∈ plane 5 := by
  intro j hj
  unfold pt
  split_ifs <;> first | rfl | omega

theorem pt_plane4 (a b c d : ℝ) : pt a b c d 0 ∈ plane 4 := by
  intro j hj
  unfold pt
  split_ifs <;> first | rfl | omega

theorem unpack {y : V} (hy : y ∈ plane 5) : pt (y 0) (y 1) (y 2) (y 3) (y 4) = y := by
  funext j
  by_cases h : 5 ≤ j.val
  · exact (pt_plane _ _ _ _ _ j h).trans (hy j h).symm
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem unpack4 {x : V} (hx : x ∈ plane 4) : pt (x 0) (x 1) (x 2) (x 3) 0 = x := by
  have he := unpack (show x ∈ plane 5 from fun j hj => hx j (by omega))
  rw [hx 4 (by decide)] at he
  exact he

theorem unpack3 {x : V} (hx : x ∈ plane 3) : pt (x 0) (x 1) (x 2) 0 0 = x := by
  have he := unpack4 (show x ∈ plane 4 from fun j hj => hx j (by omega))
  rw [hx 3 (by decide)] at he
  exact he

theorem smooth_pt {a b c d e : V → ℝ} {S : Region}
    (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S)
    (hc : ContDiffOn ℝ ∞ c S) (hd : ContDiffOn ℝ ∞ d S) (he : ContDiffOn ℝ ∞ e S) :
    ContDiffOn ℝ ∞ (fun x => pt (a x) (b x) (c x) (d x) (e x)) S := by
  apply contDiffOn_pi.mpr
  intro i
  unfold pt
  by_cases h : i.val = 0
  · simpa only [h, ↓reduceIte] using ha
  by_cases h₁ : i.val = 1
  · simpa [h₁] using hb
  by_cases h₂ : i.val = 2
  · simpa [h₂] using hc
  by_cases h₃ : i.val = 3
  · simpa [h₃] using hd
  by_cases h₄ : i.val = 4
  · simpa [h₄] using he
  · simp only [h, h₁, h₂, h₃, h₄, ↓reduceIte]
    exact contDiffOn_const

theorem sq5 (a b c d e : ℝ) :
    squareSum 0 5 (pt a b c d e) = a^2 + b^2 + (c^2 + d^2 + e^2) := by
  rw [Round.add_uv, Round.u, Round.v, squareSum02, squareSum25]
  rfl

theorem sq4 (x : V) : squareSum 0 4 x = x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
  norm_num [squareSum, Fin.sum_univ_succ]; ring

theorem sq3 (x : V) : squareSum 0 3 x = x 0^2 + x 1^2 + x 2^2 := by
  norm_num [squareSum, Fin.sum_univ_succ]; ring

def amp (r : ℝ) : ℝ := 2/(1+r)
def ht (r : ℝ) : ℝ := (1-r)/(1+r)

theorem radius {r : ℝ} (hr : 0 ≤ r) : amp r ^2 * r + ht r ^2 = 1 := by
  have : 0 < 1 + r := by linarith
  unfold amp ht
  field_simp
  ring

theorem amp_pos {r : ℝ} (hr : 0 ≤ r) : 0 < amp r := by unfold amp; positivity

theorem amp_eq {r : ℝ} (hr : 0 ≤ r) : 1 + ht r = amp r := by
  have : 0 < 1 + r := by linarith
  unfold ht amp
  field_simp
  ring

theorem smooth_rad {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 ≤ f x) :
    ContDiff ℝ ∞ (fun x => amp (f x)) ∧ ContDiff ℝ ∞ (fun x => ht (f x)) := by
  have h (x : V) : 1 + f x ≠ 0 := by linarith [hp x]
  exact ⟨contDiff_const.div (contDiff_const.add hf) h,
    (contDiff_const.sub hf).div (contDiff_const.add hf) h⟩

def r (x : V) := squareSum 0 4 x
def hemi (s : ℝ) : Region := {y ∈ sphere 4 | 0 ≤ s * y 2}

def ball (s : ℝ) (x : V) : V :=
  pt (amp (r x) * x 0) (amp (r x) * x 1) (s * ht (r x))
    (amp (r x) * x 2) (amp (r x) * x 3)

def inv (s : ℝ) (y : V) : V := pt (y 0 / (1+s*y 2)) (y 1 / (1+s*y 2))
  (y 3 / (1+s*y 2)) (y 4 / (1+s*y 2)) 0

theorem r_nonneg (x : V) : 0 ≤ r x := by rw [r,sq4]; positivity

theorem smooth_ball (s : ℝ) : SmoothOn (ball s) (disk 4) := by
  have h : ContDiff ℝ ∞ r := by unfold r; simp only [sq4]; fun_prop
  obtain ⟨a,b⟩ := smooth_rad h r_nonneg
  apply SmoothOn.of_contDiff
  rw [← contDiffOn_univ]
  apply smooth_pt
  all_goals first | exact contDiffOn_const.mul b.contDiffOn | exact a.contDiffOn.mul (by fun_prop)

theorem smooth_inv (s : ℝ) : SmoothOn (inv s) (hemi s) := by
  let U : Region := {y | 0 < 1+s*y 2}
  have hd : ContDiff ℝ ∞ (fun y : V => 1+s*y 2) := by fun_prop
  have hu : IsOpen U := isOpen_lt continuous_const hd.continuous
  have hn : ∀ y ∈ U, 1+s*y 2 ≠ 0 := fun y h => (show 0 < 1+s*y 2 from h).ne'
  have hs : ContDiffOn ℝ ∞ (inv s) U := by
    apply smooth_pt
    all_goals first | exact contDiffOn_const | exact ContDiffOn.div (by fun_prop) hd.contDiffOn hn
  exact fun y hy => ⟨U,hu,show 0 < 1+s*y 2 by linarith [hy.2],inv s,hs,fun _ _ => rfl⟩

variable {s : ℝ} {x y : V}

theorem ball_height (h : s^2 = 1) (x : V) : s * ball s x 2 = ht (r x) := by
  change s * (s * ht (r x)) = _
  rw [← mul_assoc, ← sq, h, one_mul]

theorem ball_maps (h : s^2 = 1) : MapsTo (ball s) (disk 4) (hemi s) := by
  intro x hx
  refine ⟨⟨pt_plane _ _ _ _ _, ?_⟩, ?_⟩
  · change squareSum 0 5 (ball s x) = 1
    rw [ball,sq5,mul_pow s,h,one_mul,← radius (r_nonneg x)]
    conv_rhs => lhs; rhs; rw [r,sq4]
    ring
  · rw [ball_height h]
    exact div_nonneg (sub_nonneg.mpr hx.2) (by linarith [r_nonneg x])

theorem inv_ball (h : s^2 = 1) (hx : x ∈ disk 4) : inv s (ball s x) = x := by
  rw [inv,ball_height h,amp_eq (r_nonneg x)]
  have hn := (amp_pos (r_nonneg x)).ne'
  change pt (amp (r x) * x 0 / _) (amp (r x) * x 1 / _) (amp (r x) * x 2 / _)
    (amp (r x) * x 3 / _) 0 = x
  simp only [mul_div_cancel_left₀ _ hn]
  exact unpack4 hx.1

theorem r_inv (h : s^2 = 1) (hy : y ∈ hemi s) :
    r (inv s y) = (1 - s * y 2)/(1 + s * y 2) := by
  have e := Round.sum hy.1
  rw [Round.u,Round.v,squareSum02,squareSum25] at e
  have hn : 0 < 1+s*y 2 := by linarith [hy.2]
  rw [r,sq4]
  change (y 0 / _)^2 + (y 1 / _)^2 + (y 3 / _)^2 + (y 4 / _)^2 = _
  field_simp
  nlinarith [congrArg (fun w => w * y 2^2) h]

theorem inv_maps (h : s^2 = 1) : MapsTo (inv s) (hemi s) (disk 4) := by
  intro y hy
  refine ⟨pt_plane4 _ _ _ _, ?_⟩
  change r (inv s y) ≤ 1
  rw [r_inv h hy]
  exact (div_le_one (by linarith [hy.2] : 0 < 1+s*y 2)).mpr (by linarith [hy.2])

theorem ball_inv (h : s^2 = 1) (hy : y ∈ hemi s) : ball s (inv s y) = y := by
  have hn : 0 < 1+s*y 2 := by linarith [hy.2]
  have ha : amp (r (inv s y)) = 1+s*y 2 := by
    have e : 1 + (1 - s*y 2)/(1+s*y 2) = 2/(1+s*y 2) := by field_simp; ring
    rw [r_inv h hy, amp, e]
    field_simp
  have ht' : s * ht (r (inv s y)) = y 2 := by
    have e := (amp_eq (r_nonneg (inv s y))).trans ha
    rw [show ht (r (inv s y)) = s*y 2 by linarith, ← mul_assoc, ← sq, h, one_mul]
  rw [ball,ha,ht']
  change pt ((1+s*y 2) * (y 0 / _)) ((1+s*y 2) * (y 1 / _)) (y 2)
    ((1+s*y 2) * (y 3 / _)) ((1+s*y 2) * (y 4 / _)) = _
  simp only [mul_div_cancel₀ _ hn.ne']
  exact unpack hy.1.1

theorem ball_diff (h : s^2 = 1) : IsDiff (ball s) (disk 4) (hemi s) :=
  ⟨⟨ball_maps h, smooth_ball s, inv s, fun _ hx => inv_ball h hx,
    (smooth_inv s).mono (ball_maps h).image_subset⟩,
    fun y hy => ⟨inv s y, inv_maps h hy,ball_inv h hy⟩⟩

theorem ball_emb (h : s^2 = 1) : IsEmb (ball s) (disk 4) (sphere 4) :=
  Partner.emb_target (ball_diff h).toIsEmb (fun _ hy => hy.1)

theorem disk_zero (x : V) (hx : x ∈ disk 4) : ht (r x) = 0 ↔ x ∈ sphere 3 := by
  have hn : 1 + r x ≠ 0 := by linarith [r_nonneg x]
  constructor
  · intro h
    have e : 1-r x = 0 := (div_eq_zero_iff.mp h).resolve_right hn
    exact ⟨hx.1, show r x = 1 by linarith⟩
  · intro h
    simp [ht, show r x = 1 from h.2]

theorem ball_eq (s t : ℝ) (hx : x ∈ sphere 3) : ball s x = ball t x := by
  simp [ball, ht,show r x = 1 from hx.2]

theorem equator (h : s^2 = 1) :
    hemi s ∩ hemi (-s) = ball s '' sphere 3 := by
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    have hz := hy'.2
    obtain ⟨x,hx,rfl⟩ := (ball_diff h).onto hy
    rw [neg_mul,ball_height h] at hz
    have hv := hy.2
    rw [ball_height h] at hv
    exact ⟨x,(disk_zero _ hx).mp (by linarith),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hd : x ∈ disk 4 := ⟨hx.1, le_of_eq hx.2⟩
    exact ⟨ball_maps h hd, ball_eq s (-s) hx ▸ ball_maps (by rw [neg_sq,h]) hd⟩

theorem union_hemi (s : ℝ) : hemi s ∪ hemi (-s) = sphere 4 := by
  refine Subset.antisymm (union_subset (fun _ hy => hy.1) (fun _ hy => hy.1)) ?_
  intro y hy
  rcases le_total 0 (s*y 2) with h|h
  · exact Or.inl ⟨hy,h⟩
  · exact Or.inr ⟨hy,by rw [neg_mul]; linarith⟩

theorem opposite (m : RoundInputs) (h : s^2 = 1) :
    sphere 4 \ ball s '' int4 (disk 4) = hemi (-s) := by
  symm
  apply Round.outside_region (ball_emb h)
  · rw [(ball_diff h).image, union_hemi]
  · rw [(ball_diff h).image, equator h, m.ballFace]

theorem core_iff (h : s^2 = 1) (hx : x ∈ disk 4) :
    ball s x ∈ belt ↔ x 0 = 0 ∧ x 1 = 0 := by
  have hp := (amp_pos (r_nonneg x)).ne'
  constructor
  · intro hb
    exact ⟨(mul_eq_zero.mp (show amp (r x) * x 0 = 0 from hb.2.1)).resolve_left hp,
      (mul_eq_zero.mp (show amp (r x) * x 1 = 0 from hb.2.2)).resolve_left hp⟩
  · rintro ⟨h0,h1⟩
    have hz : ball s x 0 = 0 := by change amp (r x) * x 0 = 0; rw [h0,mul_zero]
    have hw : ball s x 1 = 0 := by change amp (r x) * x 1 = 0; rw [h1,mul_zero]
    have hu : Round.u (ball s x) = 0 := by simp [Round.u,squareSum02,hz,hw]
    have hs := Round.sum ((ball_emb h).maps hx)
    exact ⟨⟨((ball_emb h).maps hx).1, show Round.u (ball s x) ≤ 1 by linarith,
      show Round.v (ball s x) = 1 by linarith⟩,hz,hw⟩

end Brunnian.KnotUnits.Stereo
