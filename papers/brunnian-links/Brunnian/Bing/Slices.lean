module

public import Brunnian.Bing.Radial

/-!
# The two pieces of each radial ball

In handle coordinates the ball is a whole three-disk at the chosen ray.
In cap coordinates it is precisely the product of the two-sphere with
the outward radial segment from radius a to radius one.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

def handleSlice (θ s : ℝ) : Region :=
  {x ∈ handle | x 0 = s*cos θ ∧ x 1 = s*sin θ}

namespace Parameters
variable (P : Parameters) {x : V} {s : ℝ}

def radialSegment (θ s : ℝ) : Region :=
  {x | ∃ t ∈ Icc P.a 1, ∃ p ∈ belt, ray θ (s*t) p = x}

theorem handle_part (θ : ℝ) (hs : s^2 = 1) (hx : x ∈ handle) :
    Round.h x ∈ P.volume θ s ↔ x ∈ handleSlice θ s := by
  have hp := Real.sqrt_pos.mpr (Round.h_rad hx)
  constructor
  · rintro ⟨⟨_,hz⟩,hr⟩
    rw [across_h] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left hp.ne'
    have h : (s * along θ x)^2 = 1 := by
      have t := squares θ x
      rw [hz',show Round.u x = 1 from hx.2.1] at t
      rw [mul_pow,hs]; linarith
    have ha : 0 < s * along θ x := by
      rw [along_h,mul_left_comm] at hr
      exact pos_of_mul_pos_right (P.r_pos.trans_le hr) hp.le
    have he : along θ x = s := by
      rw [← sign_cancel hs (along θ x),positive_sign h ha,mul_one]
    exact ⟨hx,by rw [x_of_flat hz',he],by rw [y_of_flat hz',he]⟩
  · rintro ⟨_,h0,h1⟩
    have hz : across θ x = 0 := by rw [across,h0,h1]; ring
    have ha : along θ x = s := by
      rw [along,h0,h1]
      exact along_ray θ s x
    refine ⟨⟨Round.h_emb.maps hx,by rw [across_h,hz,mul_zero]⟩,?_⟩
    rw [along_h,ha,mul_left_comm,← sq,hs,mul_one]
    exact P.r_lt.le.trans (scale_h hx)

theorem radial_part (θ : ℝ) (hs : s^2 = 1) (hx : x ∈ cap) :
    Round.k x ∈ P.volume θ s ↔ x ∈ P.radialSegment θ s := by
  constructor
  · rintro ⟨⟨_,hz⟩,hr⟩
    rw [across_k] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [along_k,mul_left_comm,r] at hr
    have low : P.a ≤ s * along θ x := by linarith
    have high : s * along θ x ≤ 1 := by
      have t := squares θ x
      rw [hz'] at t
      have h : (s * along θ x)^2 ≤ 1 := by
        rw [mul_pow,hs]
        linarith [show Round.u x ≤ 1 from hx.2.1]
      nlinarith
    refine ⟨s * along θ x,⟨low,high⟩,shadow x,shadow_cap hx,?_⟩
    rw [sign_cancel hs]
    change ray θ (along θ x) x = x
    unfold ray
    rw [← x_of_flat hz',← y_of_flat hz']
    exact Stereo.unpack hx.1
  · rintro ⟨t,ht,p,_,rfl⟩
    refine ⟨⟨Round.k_emb.maps hx,by rw [across_k,across_ray,mul_zero]⟩,?_⟩
    rw [along_k,along_ray,mul_left_comm,sign_cancel hs,r]
    exact mul_le_mul_of_nonneg_left ht.1 (by norm_num)

theorem radial_segment_sub (θ : ℝ) (hs : s^2 = 1) : P.radialSegment θ s ⊆ cap := by
  rintro _ ⟨t,ht,p,hp,rfl⟩
  apply ray_cap hp
  rw [mul_pow,hs]
  nlinarith [P.a_pos,ht.1,ht.2]

theorem radial_decomposition (θ : ℝ) (hs : s^2 = 1) :
    P.volume θ s = Round.k '' P.radialSegment θ s ∪ Round.h '' handleSlice θ s := by
  ext y
  constructor
  · intro hy
    rcases Round.cover.ge hy.1.1 with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact Or.inr ⟨x,(P.handle_part θ hs hx).mp hy,rfl⟩
    · exact Or.inl ⟨x,(P.radial_part θ hs hx).mp hy,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact (P.radial_part θ hs (P.radial_segment_sub θ hs hx)).mpr hx
    · exact (P.handle_part θ hs hx.1).mpr hx

end Parameters
end Brunnian.Bing
