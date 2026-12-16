module

public import Brunnian.Relative.Graphs

/-! # The two endpoints are the product fibers and the parallel slices -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Fibers

open Set Function KnotUnits Stereo

variable {x y : V} {q : ℝ × ℝ}

def liftRound := ball 1 ∘ Fibers.round

theorem lift_ball (hx : x ∈ block) : liftRound x ∈ plus :=
  chart_plus.maps (maps_round hx)

theorem lift_height (x : V) : liftRound x 2 = ht (r (Fibers.round x)) := by
  change 1 * _ = _
  rw [one_mul]

theorem norm_lift (x : V) :
    fstSq (liftRound x) = amp (r (Fibers.round x)) ^ 2 * fstSq (Fibers.round x) := by
  change (_ * Fibers.round x 0)^2 + (_ * Fibers.round x 1)^2 =
    _ * ((Fibers.round x 0)^2 + (Fibers.round x 1)^2)
  rw [mul_pow,mul_pow,mul_add]

theorem root_lift (hx : x ∈ block) (hm : fstSq x < 1) :
    √(weight 1 (fstSq x) (liftRound x 2)) =
      amp (r (Fibers.round x)) * scale (sndSq x) := by
  have hg := gap hx
  have hh := (block_iff.mp hx).2.2
  have hn : 0 < 1 + r (Fibers.round x) := by linarith [r_nonneg (Fibers.round x)]
  have hc := sub_pos.mpr hm
  have h := amp_pos (r_nonneg (Fibers.round x))
  have hs : weight 1 (fstSq x) (liftRound x 2) =
      (amp (r (Fibers.round x)) * scale (sndSq x))^2 := by
    rw [weight_one,lift_height,amp_eq (r_nonneg _),mul_pow,sq_scale hh]
    unfold amp ht
    field_simp
    linarith only [hg]
  rw [hs,Real.sqrt_sq (mul_nonneg h.le (scale_pos hh).le)]

theorem lift_sheet (hx : x ∈ block) (hm : fstSq x < 1) :
    liftRound x ∈ sheet 1 (first x) := by
  refine ⟨lift_ball hx,?_,?_⟩
  · change _ * (x 0 * scale (sndSq x)) = x 0 * √(weight 1 (fstSq x) _)
    rw [root_lift hx hm]; ring
  · change _ * (x 1 * scale (sndSq x)) = x 1 * √(weight 1 (fstSq x) _)
    rw [root_lift hx hm]; ring

theorem lift_inside (hx : x ∈ block) (hq : norm2 q < 1) (hy : liftRound x ∈ sheet 1 q) :
    fstSq x < 1 := by
  by_contra! hn
  have he := le_antisymm (block_iff.mp hx).2.1 hn
  have hh : r (Fibers.round x) = 1 := by
    have h := gap hx
    rw [he,sub_self,zero_mul] at h
    linarith
  have g : Good 1 (norm2 q) := ⟨⟨zero_le_one,le_rfl⟩,norm_nonneg _,hq⟩
  have e := sheet_norm g hy
  rw [norm_lift,lift_height,weight_one,hh,fst_round hx,he] at e
  norm_num [amp,ht] at e
  linarith [(block_iff.mp hx).2.2]

theorem product_sheet (hq : norm2 q < 1) : liftRound '' fiber q = sheet 1 q := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have h : fstSq x < 1 := by rw [fstSq,hx.2]; exact hq
    rw [← hx.2]
    exact lift_sheet hx.1 h
  intro y hy
  obtain ⟨z,hz,rfl⟩ := chart_plus.onto hy.1
  obtain ⟨x,hx,rfl⟩ := top.onto hz
  have hm := lift_inside hx hq hy
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  by_contra h
  have a : Good 1 (norm2 (first x)) := ⟨⟨zero_le_one,le_rfl⟩,norm_nonneg _,hm⟩
  have b : Good 1 (norm2 q) := ⟨⟨zero_le_one,le_rfl⟩,norm_nonneg _,hq⟩
  exact disjoint_left.mp (separated a b h) (lift_sheet hx hm) hy

theorem straight (t : ℝ) : sheet 0 (t,0) = front t := by
  ext x
  simp only [sheet,front,slice,mem_ofPred_eq,mem_inter_iff,weight_zero,
    Real.sqrt_one,mul_one]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

end Brunnian.Relative.Fibers

