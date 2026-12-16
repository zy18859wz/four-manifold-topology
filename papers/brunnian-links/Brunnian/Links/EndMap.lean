module

public import Brunnian.Links.EndFunction

/-! # A diffeomorphism from the punctured cap onto an open annular end -/

@[expose] public section
noncomputable section
namespace Brunnian.Ends

open Set Function KnotUnits PeripheralEnds Radial
open scoped ContDiff

variable {f g : ℝ → ℝ} {x : V} {s : ℝ}

def move (f : ℝ → ℝ) (x : V) := shrink (f (radiusToSeam x)) (toSeam x)

theorem smooth_move (hf : ContDiff ℝ ∞ f) : SmoothOn (move f) (cap \ belt) := by
  have e : move f = fun x => Round.scale (f (radiusToSeam x) * (radiusToSeam x)⁻¹) 1 x := by
    funext x
    simp only [move,toSeam,shrink,Round.scale_scale,one_mul]
  rw [e]
  apply Round.smooth_scale _ (.of_contDiff contDiff_const)
  obtain ⟨h₁,h₂⟩ := Round.smooth_root (X := cap \ belt) Round.smooth_u (fun _ h => norm_pos h)
  intro x hx
  obtain ⟨U,ho,hu,v,hv,ev⟩ := h₁ x hx
  obtain ⟨W,hw,hxw,w,hc,ew⟩ := h₂ x hx
  refine ⟨_,ho.inter hw,⟨hu,hxw⟩,fun y => f (v y) * w y,
    (hf.comp_contDiffOn (hv.mono inter_subset_left)).mul (hc.mono inter_subset_right),?_⟩
  intro y hy
  exact congrArg₂ (· * ·) (congrArg f (ev ⟨hy.1,hy.2.1⟩)) (ew ⟨hy.1,hy.2.2⟩)

theorem seam_at (h : x ∈ seam) (p : 0 < s) : toSeam (shrink s x) = x := by
  have a : radiusToSeam (shrink s x) = s := by rw [rad_shrink p.le,rad_seam h,mul_one]
  rw [toSeam,a]
  simp [shrink,Round.scale_scale,p.ne']

theorem from_seam (h : x ∈ cap \ belt) : shrink (radiusToSeam x) (toSeam x) = x := by
  simp [toSeam,shrink,Round.scale_scale,(radius_pos h).ne']

theorem move_fixed (e : ∀ x, 3/4 ≤ x → f x = x) (h : x ∈ cap \ belt)
    (r : 3/4 ≤ radiusToSeam x) : move f x = x := by rw [move,e _ r,from_seam h]

theorem above_sub : above (push 0) ⊆ cap \ belt := by
  rw [← above_zero]
  exact fun _ hx => ⟨hx.1,push_zero.trans hx.2⟩

theorem move_maps : MapsTo (move push) (cap \ belt) (above (push 0)) := by
  intro x hx
  have h := push_mono (radius_pos hx)
  have p := push_zero.trans h
  have l : push (radiusToSeam x) ≤ 1 :=
    (push_mono.monotone (radius_le hx)).trans_eq (push_fixed (by norm_num))
  refine ⟨(parallel ⟨p.le,l⟩ p (seam_map hx)).1,?_⟩
  rw [move,rad_shrink p.le,rad_seam (seam_map hx),mul_one]
  exact h

theorem move_left (e : LeftInverse g push) :
    LeftInvOn (move g) (move push) (cap \ belt) := by
  intro x hx
  have p := push_zero.trans (push_mono (radius_pos hx))
  rw [move,move,rad_shrink p.le,rad_seam (seam_map hx),mul_one,e _,
    seam_at (seam_map hx) p,from_seam hx]

theorem move_onto : SurjOn (move push) (cap \ belt) (above (push 0)) := by
  intro x hx
  have a := above_sub hx
  obtain ⟨s,hs,eq⟩ := push_onto (show radiusToSeam x ∈ Ioc (push 0) 1 from
    ⟨hx.2,radius_le a⟩)
  refine ⟨_,parallel ⟨hs.1.le,hs.2⟩ hs.1 (seam_map a),?_⟩
  rw [move,rad_shrink hs.1.le,rad_seam (seam_map a),mul_one,
    seam_at (seam_map a) hs.1,eq,from_seam a]

theorem end_diff : IsDiff (move push) (cap \ belt) (cap \ shrink (push 0) '' cap) := by
  obtain ⟨g,hg,e,_⟩ := inverse_exists
  rw [← above_pos push_zero]
  exact ⟨⟨move_maps,smooth_move push_smooth,move g,move_left e,
    (smooth_move hg).mono (move_maps.image_subset.trans above_sub)⟩,move_onto⟩

end Brunnian.Ends
