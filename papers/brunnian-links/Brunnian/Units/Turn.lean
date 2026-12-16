module

public import Brunnian.Partner.Affine
public import Brunnian.Units.Tubed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Exchanging the two faces of a product annulus

For the chosen round left ball, inversion in the sphere of radius squared
21/100 about (−2/5,0,0) interchanges the outer unit sphere with the sphere
of radius 1/4 about (−1/2,0,0). These formulas give a smooth involution of
the four-dimensional annulus, keeping the S¹ coordinate. This avoids
choosing abstract product coordinates for an off-center annulus.
-/

@[expose] public section

noncomputable section

namespace Brunnian.KnotUnits.Turn

open Set Function
open scoped ContDiff

/-- Squared radius in the outer ball. -/
def q (x : V) : ℝ := squareSum 2 5 x

/-- Squared radius in the normalized inner ball. -/
def l (x : V) : ℝ := q (fiberBall 2 4 x)

/-- One hundred times the squared distance to the inversion center. -/
def den (x : V) : ℝ := 20 * q x + 5 * l x - 4

def flip (x : V) : V := fiberBall ((21 / den x - 1) * (2/5)) (21 / den x) x

variable {x : V}

theorem outer_fiberBall (x : V) (c r : ℝ) :
    q (fiberBall c r x) = c ^ 2 + 2 * r * c * x 2 + r ^ 2 * q x := by
  simp only [q, squareSum25]
  norm_num [fiberBall]
  ring

theorem inner_eq (x : V) : l x = 4 + 16 * x 2 + 16 * q x := by
  rw [l, outer_fiberBall]
  ring

theorem fiberBall_base (c r : ℝ) (hx : x ∈ cylinder) : fiberBall c r x ∈ cylinder := by
  constructor
  · intro i hi
    simp [fiberBall, show ¬i.val < 2 by omega, show i.val ≠ 2 by omega, hx.1 i hi]
  · rw [squareSum02]
    exact (squareSum02 x).symm.trans hx.2

theorem unleft (x : V) : fiberBall 2 4 (leftHole x) = x := by
  change (fiberBall 2 4 ∘ fiberBall (-(1/2)) (1/4)) x = x
  rw [fiberBall_comp]
  norm_num

theorem reunite (x : V) : leftHole (fiberBall 2 4 x) = x := by
  change (fiberBall (-(1/2)) (1/4) ∘ fiberBall 2 4) x = x
  rw [fiberBall_comp]
  norm_num

theorem handle_base (h : x ∈ handle) : x ∈ cylinder := ⟨h.1, h.2.1⟩

theorem inside_iff (std : HandleFacts) (h : x ∈ cylinder) :
    x ∈ int4 handle ↔ q x < 1 := by
  constructor
  · intro hx
    refine lt_of_le_of_ne hx.1.2.2 ?_
    intro he
    have hb : x ∈ bd4 handle := by rw [std.boundary]; exact ⟨h.1, h.2, he⟩
    exact hb.2 hx
  · intro hq
    by_contra hx
    have hb : x ∈ bd4 handle := ⟨⟨h.1, h.2, hq.le⟩, hx⟩
    rw [std.boundary] at hb
    exact hq.ne hb.2.2

theorem annulus_iff (std : HandleFacts) : x ∈ leftAnnulus ↔ x ∈ handle ∧ 1 ≤ l x := by
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, le_of_not_gt fun h => hn ⟨fiberBall 2 4 x, ?_, reunite x⟩⟩
    exact (inside_iff std (fiberBall_base _ _ (handle_base hx))).mpr h
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rw [l, unleft] at h
    exact (not_lt_of_ge h) ((inside_iff std (handle_base (inside_subset hy))).mp hy)

theorem inner_face_iff : x ∈ leftHole '' seam ↔ x ∈ cylinder ∧ l x = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fiberBall_base _ _ ⟨hy.1, hy.2.1⟩, by rw [l, unleft]; exact hy.2.2⟩
  · rintro ⟨hx, hl⟩
    have h := fiberBall_base 2 4 hx
    exact ⟨fiberBall 2 4 x, ⟨h.1, h.2, hl⟩, reunite x⟩

theorem den_pos (std : HandleFacts) (h : x ∈ leftAnnulus) : 0 < den x := by
  have hq : 0 ≤ q x := by rw [q, squareSum25]; positivity
  unfold den
  linarith [(annulus_iff std).mp h |>.2]

theorem q_flip (hd : den x ≠ 0) :
    q (flip x) = 1 + (21/4) * (1 - l x) / den x := by
  rw [flip, outer_fiberBall]
  field_simp
  rw [den, inner_eq]
  ring

theorem l_flip (hd : den x ≠ 0) :
    l (flip x) = 1 + 84 * (1 - q x) / den x := by
  rw [inner_eq, q_flip hd]
  have he : flip x 2 = (21 / den x - 1) * (2/5) + (21 / den x) * x 2 := rfl
  rw [he]
  field_simp
  rw [den, inner_eq]
  ring

theorem den_flip (hd : den x ≠ 0) : den (flip x) = 441 / den x := by
  rw [den, q_flip hd, l_flip hd]
  field_simp
  rw [den]
  ring

theorem flip_flip (hd : den x ≠ 0) : flip (flip x) = x := by
  rw [flip, den_flip hd, flip]
  change (fiberBall ((21 / (441 / den x) - 1) * (2/5)) (21 / (441 / den x)) ∘
    fiberBall ((21 / den x - 1) * (2/5)) (21 / den x)) x = x
  rw [fiberBall_comp]
  have h1 : (21 / (441 / den x) - 1) * (2/5) +
      21 / (441 / den x) * ((21 / den x - 1) * (2/5)) = 0 := by field_simp; ring
  have h2 : 21 / (441 / den x) * (21 / den x) = 1 := by field_simp; ring
  rw [h1, h2, fiberBall_zero_one, id_eq]

theorem maps (std : HandleFacts) : MapsTo flip leftAnnulus leftAnnulus := by
  intro x hx
  obtain ⟨hh, hl⟩ := (annulus_iff std).mp hx
  have hb : flip x ∈ cylinder := fiberBall_base _ _ (handle_base hh)
  have hd := den_pos std hx
  refine (annulus_iff std).mpr ⟨⟨hb.1, hb.2, ?_⟩, ?_⟩
  · change q (flip x) ≤ 1
    rw [q_flip hd.ne']
    exact add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr hl)) hd.le)
  · rw [l_flip hd.ne']
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hh.2.2)) hd.le)

theorem smooth (std : HandleFacts) : SmoothOn flip leftAnnulus := by
  have hd : ContDiff ℝ ∞ den := by
    unfold den l q
    simp only [squareSum25]
    have hf := fiberBall_smooth 2 4
    fun_prop
  let U := {x | den x ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun hd.continuous continuous_const
  have hs : ContDiffOn ℝ ∞ (fun x => 21 / den x) U :=
    contDiffOn_const.div hd.contDiffOn (fun _ h => h)
  have hm : ContDiffOn ℝ ∞ flip U := by
    apply contDiffOn_pi.mpr
    intro i
    by_cases h : i.val < 2
    · simp only [flip, fiberBall, ite_eq_left h]
      fun_prop
    · simp only [flip, fiberBall, ite_eq_right h]
      by_cases h' : i.val = 2 <;> simp [h'] <;> fun_prop
  exact fun _ hx => ⟨U, hu, (den_pos std hx).ne', flip, hm, fun _ _ => rfl⟩

theorem diffeo (std : HandleFacts) : IsDiff flip leftAnnulus leftAnnulus := by
  have h := smooth std
  exact ⟨⟨maps std, h, flip, fun _ hx => flip_flip (den_pos std hx).ne',
    h.mono (maps std).image_subset⟩,
    fun x hx => ⟨flip x, maps std hx, flip_flip (den_pos std hx).ne'⟩⟩

theorem outer_subset (std : HandleFacts) : seam ⊆ leftAnnulus := by
  intro x hx
  refine ⟨seam_subset_handle hx, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hn : leftHole y ∈ bd4 handle := std.boundary.symm ▸ hx
  exact hn.2 ((leftHole_emb std).maps (inside_subset hy))

theorem inner_subset (std : HandleFacts) : leftHole '' seam ⊆ leftAnnulus := by
  rintro _ ⟨x, hx, rfl⟩
  refine (annulus_iff std).mpr ⟨inside_subset ((leftHole_emb std).maps (seam_subset_handle hx)), ?_⟩
  rw [l, unleft]
  exact le_of_eq hx.2.2.symm

theorem outer_to_inner (std : HandleFacts) : MapsTo flip seam (leftHole '' seam) := by
  intro x hx
  have hd := den_pos std (outer_subset std hx)
  refine inner_face_iff.mpr ⟨fiberBall_base _ _ ⟨hx.1, hx.2.1⟩, ?_⟩
  rw [l_flip hd.ne', show q x = 1 from hx.2.2]
  simp

theorem inner_to_outer (std : HandleFacts) : MapsTo flip (leftHole '' seam) seam := by
  intro x hx
  have hd := den_pos std (inner_subset std hx)
  obtain ⟨hc, hl⟩ := inner_face_iff.mp hx
  have h := fiberBall_base ((21 / den x - 1) * (2/5)) (21 / den x) hc
  refine ⟨h.1, h.2, ?_⟩
  change q (flip x) = 1
  rw [q_flip hd.ne', hl]
  simp

theorem exchange (std : HandleFacts) :
    IsDiff flip seam (leftHole '' seam) ∧ IsDiff flip (leftHole '' seam) seam := by
  have f := (diffeo std).toIsEmb
  exact ⟨⟨f.restrict (outer_subset std) (outer_to_inner std),
      fun x hx => ⟨flip x, inner_to_outer std hx, flip_flip (den_pos std (inner_subset std hx)).ne'⟩⟩,
    ⟨f.restrict (inner_subset std) (inner_to_outer std),
      fun x hx => ⟨flip x, outer_to_inner std hx, flip_flip (den_pos std (outer_subset std hx)).ne'⟩⟩⟩

end Brunnian.KnotUnits.Turn
