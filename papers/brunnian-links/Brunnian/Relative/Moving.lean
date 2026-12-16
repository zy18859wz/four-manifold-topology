module

public import Brunnian.Relative.Endpoints

/-!
# Moving the parallel disks

For any prescribed distinct base points, a single linear homotopy takes
them to distinct points on a diameter while staying injective. Combining
this with the radial interpolation straightens the whole family.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function

/-- Ordinary neat isotopy extension in a ball. The boundary of a disk is
allowed to move along the equator. See Wall, Differential Topology, Theorem
2.4.6. Height is a boundary defining function
at both ends of each embedding, and the positive factor gives transversality. -/
def NeatExtension : Prop :=
  ∀ {ι : Type} [Finite ι] (a : ι → ℝ × V → V),
    (∀ i, SmoothOn (a i) (TrackSpace curved)) →
    (∀ t ∈ Times, ∀ i, IsEmb (fun x => a i (t,x)) curved plus) →
    (∀ t ∈ Times, Pairwise (fun i j =>
      Disjoint ((fun x => a i (t,x)) '' curved) ((fun x => a j (t,x)) '' curved))) →
    (∀ t ∈ Times, ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ curved, a i (t,x) 2 = c * x 2) →
    ∃ H : Motion true plus ∅, ∀ i x, x ∈ curved → H.last (a i (0,x)) = a i (1,x)

namespace Fibers

variable {ι : Type} {q : ι → ℝ × ℝ} {t : ℝ}

def slope (k : ℝ) (p : ℝ × ℝ) := (p.1 + k*p.2)/(1+|k|)

def slide (k : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1 + t*slope k p, (1-t)*p.2)

theorem slope_small {p : ℝ × ℝ} (h : norm2 p < 1) (k : ℝ) :
    |slope k p| < 1 := by
  unfold norm2 at h
  have h₁ : |p.1| < 1 := abs_lt.mpr ⟨by nlinarith [sq_nonneg p.2],
    by nlinarith [sq_nonneg p.2]⟩
  have h₂ : |p.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg p.1],
    by nlinarith [sq_nonneg p.1]⟩
  have d : 0 < 1+|k| := by positivity
  rw [slope,abs_div,abs_of_pos d,div_lt_one d]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg k)]

theorem slide_small {p : ℝ × ℝ} (h : norm2 p < 1) (k : ℝ) (ht : t ∈ Times) :
    norm2 (slide k p t) < 1 := by
  have hs := abs_lt.mp (slope_small h k)
  have hb : slope k p ^ 2 < 1 := by nlinarith
  have he : norm2 (slide k p t) = (1-t) * norm2 p + t * slope k p ^ 2 -
      t * (1-t) * ((p.1 - slope k p)^2 + p.2^2) := by
    unfold norm2 slide
    dsimp only
    ring
  rw [he]
  have ht' := sub_nonneg.mpr ht.2
  have hn := ht.1
  have h₁ := mul_le_mul_of_nonneg_left h.le ht'
  have h₂ := mul_le_mul_of_nonneg_left hb.le hn
  have hp : t * (1-t) * ((p.1 - slope k p)^2 + p.2^2) ≥ 0 := by positivity
  rcases hn.eq_or_lt with e | ht0
  · rw [← e]
    simpa using h
  · linarith [mul_lt_mul_of_pos_left hb ht0]

theorem choose_slope [Finite ι] (h : Injective q) :
    ∃ k : ℝ, Injective (fun i => slope k (q i)) := by
  let bad := fun p : ι × ι => ((q p.2).1 - (q p.1).1) / ((q p.1).2 - (q p.2).2)
  obtain ⟨k,hk⟩ := (finite_range bad).exists_notMem
  refine ⟨k,?_⟩
  intro i j he
  have hp : 0 < 1 + |k| := by positivity
  have e : (q i).1 + k * (q i).2 = (q j).1 + k * (q j).2 :=
    (div_left_inj₀ hp.ne').mp he
  by_cases f : (q i).2 = (q j).2
  · rw [f] at e
    exact h (Prod.ext (by linarith) f)
  · exact False.elim (hk ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr f)).mpr (by linarith)⟩)

theorem slide_inj {k : ℝ} (h : Injective (fun i => slope k (q i))) (ht : t ∈ Times) :
    Injective (fun i => slide k (q i) t) := by
  intro i j he
  apply h
  change slope k (q i) = slope k (q j)
  have e := congrArg Prod.fst he
  have f := congrArg Prod.snd he
  simp only [slide] at e f
  rcases ht.2.eq_or_lt with h1 | h1
  · simpa [h1] using e
  have hn : 0 < 1-t := sub_pos.mpr h1
  have h₂ := mul_left_cancel₀ hn.ne' f
  have hp : 0 < 1 + |k| := by positivity
  have h₀ : 0 < (1-t) * (1+|k|) + t :=
    add_pos_of_pos_of_nonneg (mul_pos hn hp) ht.1
  unfold slope at e ⊢
  rw [h₂] at e ⊢
  field_simp at e
  suffices h₁ : (q i).1 = (q j).1 by rw [h₁]
  apply mul_left_cancel₀ h₀.ne'
  linarith

variable {k : ℝ}

theorem good_slide {p : ℝ × ℝ} (h : norm2 p < 1) (k : ℝ) (ht : t ∈ Times) :
    Good (1-t) (norm2 (slide k p t)) :=
  ⟨⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,norm_nonneg _,slide_small h k ht⟩

def changeShape (k : ℝ) (p : ℝ × ℝ) (z : ℝ × V) :=
  bend (1-z.1) (slide k p z.1) z.2

theorem smooth_change {p : ℝ × ℝ} (h : norm2 p < 1) (k : ℝ) :
    SmoothOn (changeShape k p) (TrackSpace curved) := by
  have h₁ : SmoothOn (fun z : ℝ × V => (slide k p z.1).1) (TrackSpace curved) :=
    .of_contDiff (by unfold slide; fun_prop)
  have h₂ : SmoothOn (fun z : ℝ × V => (slide k p z.1).2) (TrackSpace curved) :=
    .of_contDiff (by unfold slide; fun_prop)
  have ht : SmoothOn (fun z : ℝ × V => 1-z.1) (TrackSpace curved) :=
    .of_contDiff (by fun_prop)
  exact varying_bend ht h₁ h₂ (.of_contDiff contDiff_snd) (fun _ hz => hz.2)
    (fun _ hz => good_slide h k hz.1)

theorem change_image {p : ℝ × ℝ} (h : norm2 p < 1) (k : ℝ) (ht : t ∈ Times) :
    (fun x => changeShape k p (t,x)) '' curved = sheet (1-t) (slide k p t) :=
  (bend_diff (good_slide h k ht)).image

theorem straighten [Finite ι] (P : NeatExtension) (hq : ∀ i, norm2 (q i) < 1)
    (hk : Injective (fun i => slope k (q i))) :
    Isotopic true plus ∅ (fun i => liftRound '' fiber (q i))
      (fun i => front (slope k (q i))) := by
  let A (i : ι) := changeShape k (q i)
  have emb (t : ℝ) (ht : t ∈ Times) (i : ι) :
      IsEmb (fun x => A i (t,x)) curved plus :=
    (bend_diff (good_slide (hq i) k ht)).toIsEmb.restrict Subset.rfl
      (fun _ hx => (bend_maps (good_slide (hq i) k ht) hx).1)
  have dis (t : ℝ) (ht : t ∈ Times) :
      Pairwise (fun i j => Disjoint ((fun x => A i (t,x)) '' curved)
        ((fun x => A j (t,x)) '' curved)) := by
    intro i j hij
    unfold A
    rw [change_image (hq i) k ht,change_image (hq j) k ht]
    exact separated (good_slide (hq i) k ht) (good_slide (hq j) k ht)
      ((slide_inj hk ht).ne hij)
  have hei (t : ℝ) (ht : t ∈ Times) (i : ι) :
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ curved, A i (t,x) 2 = c * x 2 :=
    ⟨_,(good_slide (hq i) k ht).peak_pos,fun _ _ => rfl⟩
  obtain ⟨H,e⟩ := P A (fun i => smooth_change (hq i) k) emb dis hei
  refine ⟨H,fun i => ?_⟩
  have h : EqOn (H.last ∘ fun x => A i (0,x)) (fun x => A i (1,x)) curved :=
    fun _ hx => e i _ hx
  have eq := image_congr h
  rw [image_comp] at eq
  unfold A at eq
  rw [change_image (hq i) k (left_mem_Icc.mpr zero_le_one),
    change_image (hq i) k (right_mem_Icc.mpr zero_le_one)] at eq
  change H.last '' (liftRound '' fiber (q i)) = front (slope k (q i))
  rw [product_sheet (hq i)]
  simpa [slide,straight] using eq

end Fibers
end Brunnian.Relative

