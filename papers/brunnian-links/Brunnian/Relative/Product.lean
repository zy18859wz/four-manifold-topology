module

public import Brunnian.Relative.Calculus

/-!
# A smooth rounding of the product of two closed disks

Send (a,b) to (a √(1-|b|²/2), b √(1-|a|²/2)). The resulting map is a
homeomorphism onto the closed four-ball. It preserves the boundary and
is a diffeomorphism off the corner torus. All finite families of interior
parallel fibers thus lie in its smooth locus.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Fibers

open Set Function KnotUnits Stereo

def norm2 (q : ℝ × ℝ) := q.1 ^ 2 + q.2 ^ 2
def first (x : V) : ℝ × ℝ := (x 0,x 1)
def second (x : V) : ℝ × ℝ := (x 2,x 3)
def fstSq (x : V) := norm2 (first x)
def sndSq (x : V) := norm2 (second x)

def fiber (q : ℝ × ℝ) := {x ∈ block | first x = q}

def scale (s : ℝ) := √(1 - s/2)
def round (x : V) :=
  pt (x 0 * scale (sndSq x)) (x 1 * scale (sndSq x))
    (x 2 * scale (fstSq x)) (x 3 * scale (fstSq x)) 0

def discr (a b : ℝ) := (a-b)^2 + 4*(1-a-b)
def recover (a b : ℝ) := (2 - √(discr a b) + a-b)/2
def unround (x : V) :=
  pt (x 0 / scale (recover (sndSq x) (fstSq x)))
    (x 1 / scale (recover (sndSq x) (fstSq x)))
    (x 2 / scale (recover (fstSq x) (sndSq x)))
    (x 3 / scale (recover (fstSq x) (sndSq x))) 0

variable {x y : V} {a b : ℝ}

theorem norm_nonneg (q : ℝ × ℝ) : 0 ≤ norm2 q := by unfold norm2; positivity

theorem block_iff : x ∈ block ↔ x ∈ plane 4 ∧ fstSq x ≤ 1 ∧ sndSq x ≤ 1 := by
  have e : squareSum 2 4 x = x 2 ^ 2 + x 3 ^ 2 := by norm_num [squareSum, Fin.sum_univ_succ]
  simp only [block,mem_ofPred_eq,squareSum02,e]
  rfl

theorem split4 (x : V) : squareSum 0 4 x = fstSq x + sndSq x := by
  rw [sq4, add_assoc (x 0 ^ 2 + x 1 ^ 2)]
  rfl

theorem scale_pos (h : a ≤ 1) : 0 < scale a :=
  Real.sqrt_pos.mpr (by linarith)

theorem sq_scale (h : a ≤ 1) : scale a ^ 2 = 1 - a/2 :=
  Real.sq_sqrt (by linarith)

theorem fst_round (h : x ∈ block) : fstSq (round x) = fstSq x * (1-sndSq x/2) := by
  change (x 0 * _) ^ 2 + (x 1 * _) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * _
  rw [mul_pow,mul_pow,sq_scale (block_iff.mp h).2.2,add_mul]

theorem snd_round (h : x ∈ block) : sndSq (round x) = sndSq x * (1-fstSq x/2) := by
  change (x 2 * _) ^ 2 + (x 3 * _) ^ 2 = (x 2 ^ 2 + x 3 ^ 2) * _
  rw [mul_pow,mul_pow,sq_scale (block_iff.mp h).2.1,add_mul]

theorem gap (h : x ∈ block) :
    1 - r (round x) = (1 - fstSq x) * (1 - sndSq x) := by
  rw [r,split4,fst_round h,snd_round h]; ring

theorem maps_round : MapsTo round block (disk 4) := by
  intro x hx
  have h := block_iff.mp hx
  refine ⟨pt_plane4 _ _ _ _,sub_nonneg.mp ?_⟩
  change 0 ≤ 1 - r (round x)
  rw [gap hx]
  exact mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr h.2.2)

theorem discr_round (h : x ∈ block) :
    discr (fstSq (round x)) (sndSq (round x)) = (2-fstSq x-sndSq x)^2 := by
  rw [fst_round h,snd_round h,discr]; ring

theorem discr_comm (a b : ℝ) : discr a b = discr b a := by unfold discr; ring

theorem recovers (h : x ∈ block) :
    recover (fstSq (round x)) (sndSq (round x)) = fstSq x ∧
    recover (sndSq (round x)) (fstSq (round x)) = sndSq x := by
  obtain ⟨_,h1,h2⟩ := block_iff.mp h
  unfold recover
  rw [discr_comm (sndSq (round x)),discr_round h, Real.sqrt_sq (by linarith : 0 ≤ 2-fstSq x-sndSq x),
    fst_round h,snd_round h]
  constructor <;> ring

theorem undo : LeftInvOn unround round block := by
  intro x hx
  have h := block_iff.mp hx
  rw [unround,(recovers hx).1,(recovers hx).2]
  change pt (x 0 * _ / _) (x 1 * _ / _) (x 2 * _ / _) (x 3 * _ / _) 0 = x
  simp only [mul_div_cancel_right₀ _ (scale_pos h.2.1).ne',
    mul_div_cancel_right₀ _ (scale_pos h.2.2).ne']
  exact unpack4 h.1

theorem recover_le (h : a+b ≤ 1) : recover a b ≤ 1 := by
  have e : 0 ≤ discr a b := by unfold discr; nlinarith [sq_nonneg (a-b)]
  have k : a-b ≤ √(discr a b) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt e]
    unfold discr
    linarith
  unfold recover
  linarith

theorem recover_eq (h : a+b ≤ 1) :
    recover a b * (1 - recover b a/2) = a := by
  have e : 0 ≤ discr a b := by unfold discr; nlinarith [sq_nonneg (a-b)]
  unfold recover
  rw [discr_comm b a]
  have sq := Real.sq_sqrt e
  unfold discr at sq ⊢
  nlinarith only [sq]

theorem arms (h : y ∈ disk 4) : fstSq y + sndSq y ≤ 1 ∧ sndSq y + fstSq y ≤ 1 := by
  have p := h.2
  rw [split4] at p
  exact ⟨p, by linarith⟩

theorem unpacked (hy : y ∈ disk 4) :
    fstSq (unround y) = recover (fstSq y) (sndSq y) ∧
    sndSq (unround y) = recover (sndSq y) (fstSq y) := by
  suffices h : ∀ (u v a b : ℝ), a+b ≤ 1 → u ^ 2 + v ^ 2 = a →
      (u / scale (recover b a)) ^ 2 + (v / scale (recover b a)) ^ 2 = recover a b from
    ⟨h (y 0) (y 1) _ _ (arms hy).1 rfl, h (y 2) (y 3) _ _ (arms hy).2 rfl⟩
  intro u v a b hab e
  have k := recover_le (show b+a ≤ 1 by linarith)
  rw [div_pow,div_pow,← add_div,e,div_eq_iff (pow_ne_zero _ (scale_pos k).ne'),
    sq_scale k,recover_eq hab]

theorem maps_unround : MapsTo unround (disk 4) block := by
  intro y hy
  rw [block_iff,(unpacked hy).1,(unpacked hy).2]
  exact ⟨pt_plane4 _ _ _ _,recover_le (arms hy).1,recover_le (arms hy).2⟩

theorem redo : LeftInvOn round unround (disk 4) := by
  intro y hy
  rw [round,(unpacked hy).1,(unpacked hy).2]
  change pt (y 0 / _ * _) (y 1 / _ * _) (y 2 / _ * _) (y 3 / _ * _) 0 = y
  simp only [div_mul_cancel₀ _ (scale_pos (recover_le (arms hy).1)).ne',
    div_mul_cancel₀ _ (scale_pos (recover_le (arms hy).2)).ne']
  exact unpack4 hy.1

theorem smooth_fstSq {S : Region} : SmoothOn fstSq S := by
  apply SmoothOn.of_contDiff
  unfold fstSq norm2 first
  fun_prop

theorem smooth_sndSq {S : Region} : SmoothOn sndSq S := by
  apply SmoothOn.of_contDiff
  unfold sndSq norm2 second
  fun_prop

theorem smooth_scale {S : Region} {f : V → ℝ} (hf : SmoothOn f S)
    (h : ∀ x ∈ S, f x ≤ 1) : SmoothOn (fun x => scale (f x)) S := by
  apply ((SmoothOn.const 1).sub (hf.div (SmoothOn.const 2) (by intros; norm_num))).sqrt
  intro x hx
  linarith [h x hx]

theorem smooth_round : SmoothOn round block := by
  have h := smooth_scale (S := block) smooth_fstSq (fun _ hx => (block_iff.mp hx).2.1)
  have k := smooth_scale (S := block) smooth_sndSq (fun _ hx => (block_iff.mp hx).2.2)
  have s (i : Fin 10) : SmoothOn (fun x => x i) block := .of_contDiff (by fun_prop)
  exact SmoothOn.point ((s 0).mul k) ((s 1).mul k) ((s 2).mul h) ((s 3).mul h) (.const 0)

theorem continuous_unround : ContinuousOn unround (disk 4) := by
  have ha : Continuous (fun x : V => scale (recover (fstSq x) (sndSq x))) := by
    unfold scale recover discr fstSq sndSq norm2 first second
    fun_prop
  have hb : Continuous (fun x : V => scale (recover (sndSq x) (fstSq x))) := by
    unfold scale recover discr fstSq sndSq norm2 first second
    fun_prop
  apply continuousOn_pi.mpr
  intro i
  unfold unround pt
  split_ifs
  · exact (continuous_apply 0).continuousOn.div hb.continuousOn
      (fun _ h => (scale_pos (recover_le (arms h).2)).ne')
  · exact (continuous_apply 1).continuousOn.div hb.continuousOn
      (fun _ h => (scale_pos (recover_le (arms h).2)).ne')
  · exact (continuous_apply 2).continuousOn.div ha.continuousOn
      (fun _ h => (scale_pos (recover_le (arms h).1)).ne')
  · exact (continuous_apply 3).continuousOn.div ha.continuousOn
      (fun _ h => (scale_pos (recover_le (arms h).1)).ne')
  all_goals exact continuousOn_const

theorem top : TopIso round block (disk 4) :=
  ⟨maps_round,smooth_round.continuousOn,unround,maps_unround,continuous_unround,undo,redo⟩

theorem corner_iff (h : x ∈ block) : x ∈ corner ↔ fstSq x = 1 ∧ sndSq x = 1 := by
  have e : squareSum 2 4 x = x 2 ^ 2 + x 3 ^ 2 := by norm_num [squareSum, Fin.sum_univ_succ]
  simp only [corner, mem_ofPred_eq, h,true_and,squareSum02,e]
  rfl

theorem boundary (h : x ∈ block) : round x ∈ sphere 3 ↔ fstSq x = 1 ∨ sndSq x = 1 := by
  have he : round x ∈ sphere 3 ↔ squareSum 0 4 (round x) = 1 :=
    ⟨fun k => k.2,fun k => ⟨(maps_round h).1,k⟩⟩
  rw [he,← sub_eq_zero, show squareSum 0 4 (round x) - 1 =
    -((1 - fstSq x)*(1 - sndSq x)) by change r (round x) - 1 = _; linarith [gap h],
    neg_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  exact or_congr eq_comm eq_comm

theorem smooth_recover {S : Region} {f g : V → ℝ}
    (hf : SmoothOn f S) (hg : SmoothOn g S) (h : ∀ x ∈ S, 0 < discr (f x) (g x)) :
    SmoothOn (fun x => recover (f x) (g x)) S := by
  have hd := (((hf.sub hg).pow 2).add
    ((SmoothOn.const 4).mul (((SmoothOn.const 1).sub hf).sub hg))).sqrt h
  exact ((((SmoothOn.const 2).sub hd).add hf).sub hg).div (.const 2) (by intros; norm_num)

theorem smooth_unround : SmoothOn unround (round '' (block \ corner)) := by
  let S := round '' (block \ corner)
  have sub : S ⊆ disk 4 := (image_mono sdiff_subset).trans maps_round.image_subset
  have p : ∀ y ∈ S, 0 < discr (fstSq y) (sndSq y) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,ha,hb⟩ := block_iff.mp hx.1
    have pos : 0 < 2 - fstSq x - sndSq x := by
      by_contra! hn
      exact hx.2 ((corner_iff hx.1).mpr ⟨by linarith, by linarith⟩)
    rw [discr_round hx.1]
    positivity
  have a := smooth_scale (smooth_recover smooth_fstSq smooth_sndSq p)
    (fun _ hx => recover_le (arms (sub hx)).1)
  have b := smooth_scale (smooth_recover (S := S) smooth_sndSq smooth_fstSq
    (fun x hx => by rw [discr_comm]; exact p x hx))
    (fun _ hx => recover_le (arms (sub hx)).2)
  have s (i : Fin 10) : SmoothOn (fun x => x i) S := .of_contDiff (by fun_prop)
  have u := fun (x : V) (hx : x ∈ S) => scale_pos (recover_le (arms (sub hx)).1)
  have v := fun (x : V) (hx : x ∈ S) => scale_pos (recover_le (arms (sub hx)).2)
  exact SmoothOn.point ((s 0).div b v) ((s 1).div b v) ((s 2).div a u) ((s 3).div a u) (.const 0)

theorem off_corner : IsDiff round (block \ corner) (disk 4 \ round '' corner) := by
  have he := top.sdiff (show corner ⊆ block from fun _ hx => hx.1) rfl
  exact ⟨⟨he.maps,smooth_round.mono sdiff_subset,unround,undo.mono sdiff_subset,smooth_unround⟩,
    he.onto⟩

end Brunnian.Relative.Fibers
