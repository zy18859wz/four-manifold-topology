module

public import Brunnian.Relative.Compact
public import Brunnian.Relative.Faces
public import Brunnian.Units.Stereo

/-!
# The fixed pair of hemispheres and its equator

Use the third Euclidean coordinate as the height, so that the two
stereographic charts of the connected-sum construction can be reused.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo
open scoped ContDiff

def plus := hemi 1
def minus := hemi (-1)
def equator := plus ∩ minus

structure DiskFacts : Prop where
  model : ∃ D : Four, D.pts = disk 4
  edge4 : bd4 (disk 4) = sphere 3
  edge2 : edge 2 (disk 2) = sphere 1

variable {x : V}

theorem plus_iff : x ∈ plus ↔ x ∈ sphere 4 ∧ 0 ≤ x 2 := by simp [plus, hemi]

theorem minus_iff : x ∈ minus ↔ x ∈ sphere 4 ∧ x 2 ≤ 0 := by simp [minus, hemi]

theorem equator_iff : x ∈ equator ↔ x ∈ sphere 4 ∧ x 2 = 0 := by
  rw [equator, mem_inter_iff, plus_iff, minus_iff]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.ge⟩, h.1, h.2.le⟩⟩

theorem plus_sub : plus ⊆ sphere 4 := fun _ hx => hx.1
theorem minus_sub : minus ⊆ sphere 4 := fun _ hx => hx.1
theorem equator_sub : equator ⊆ plus := inter_subset_left

theorem union : plus ∪ minus = sphere 4 := union_hemi 1

theorem closed_plus : IsClosed plus :=
  (closed_sphere 4).inter (isClosed_le continuous_const (continuous_const.mul (continuous_apply _)))

theorem closed_minus : IsClosed minus :=
  (closed_sphere 4).inter (isClosed_le continuous_const (continuous_const.mul (continuous_apply _)))

theorem chart_plus : IsDiff (ball 1) (disk 4) plus := ball_diff (by norm_num)

theorem chart_minus : IsDiff (ball (-1)) (disk 4) minus := ball_diff (by norm_num)

theorem boundary_plus (P : DiskFacts) : bd4 plus = equator := by
  have he : ball 1 '' bd4 (disk 4) = bd4 plus := chart_plus.image_edge 4
  rw [P.edge4] at he
  exact he.symm.trans (Stereo.equator (by norm_num : (1 : ℝ)^2 = 1)).symm

theorem boundary_minus (P : DiskFacts) : bd4 minus = equator := by
  have he : ball (-1) '' bd4 (disk 4) = bd4 minus := chart_minus.image_edge 4
  rw [P.edge4] at he
  rw [← he, ← Stereo.equator (by norm_num : (-1 : ℝ)^2 = 1), neg_neg, inter_comm]
  rfl

theorem inside_plus (P : DiskFacts) : int4 plus = sphere 4 \ minus := by
  ext y
  constructor
  · intro h
    have hp := inside_subset h
    exact ⟨plus_sub hp, fun hn => ((boundary_plus P).ge (show y ∈ equator from ⟨hp, hn⟩)).2 h⟩
  · rintro ⟨hy, hn⟩
    by_contra h
    exact hn ((boundary_plus P).le ⟨(union.ge hy).resolve_right hn, h⟩).2

theorem plus_model (P : DiskFacts) : ∃ X : Four, X.pts = plus := by
  obtain ⟨D, hD⟩ := P.model
  exact Partner.model_image (X := D) (f := ball 1) (by rw [hD]; exact chart_plus)

theorem plus_inside (P : DiskFacts) (hx : x ∈ sphere 4) (h : 0 < x 2) : x ∈ int4 plus := by
  rw [inside_plus P]
  exact ⟨hx, fun h' => h.not_ge (minus_iff.mp h').2⟩

def mirror (x : V) := pt (x 0) (x 1) (-(x 2)) (x 3) (x 4)

theorem mirror_smooth : ContDiff ℝ ∞ mirror := by
  rw [← contDiffOn_univ]
  apply smooth_pt <;> fun_prop

theorem mirror_sphere (hx : x ∈ sphere 4) : mirror x ∈ sphere 4 := by
  have h := Round.sum hx
  rw [Round.u, Round.v, squareSum02, squareSum25] at h
  refine ⟨pt_plane _ _ _ _ _, ?_⟩
  change squareSum 0 5 (mirror x) = 1
  rw [mirror, sq5, neg_sq]
  exact h

theorem mirror_minus : MapsTo mirror minus plus := by
  intro x hx
  exact plus_iff.mpr ⟨mirror_sphere hx.1, neg_nonneg.mpr (minus_iff.mp hx).2⟩

theorem mirror_plus : MapsTo mirror plus minus := by
  intro x hx
  exact minus_iff.mpr ⟨mirror_sphere hx.1, neg_nonpos.mpr (plus_iff.mp hx).2⟩

theorem mirror_twice (hx : x ∈ sphere 4) : mirror (mirror x) = x := by
  change pt (x 0) (x 1) (-(-(x 2))) (x 3) (x 4) = x
  rw [neg_neg]; exact unpack hx.1

theorem mirror_diff : IsDiff mirror plus minus :=
  ⟨⟨mirror_plus, .of_contDiff mirror_smooth, mirror, fun _ hx => mirror_twice hx.1,
    .of_contDiff mirror_smooth⟩, fun _ hx => ⟨_, mirror_minus hx, mirror_twice hx.1⟩⟩

theorem mirror_fixed : EqOn mirror id equator := by
  intro x hx
  have h := equator_iff.mp hx
  unfold mirror
  rw [show -(x 2) = x 2 by rw [h.2, neg_zero]]
  exact unpack h.1.1

theorem disk2_subset : disk 2 ⊆ disk 4 := by
  intro x hx
  refine ⟨fun j hj => hx.1 j (by omega), ?_⟩
  have h := hx.2
  rw [squareSum02] at h
  rw [sq4, hx.1 2 (by decide), hx.1 3 (by decide)]
  simpa using h

theorem small_chart : IsDiff (ball 1) (disk 2) curved := by
  apply chart_plus.toIsEmb.on_image disk2_subset
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hb := plus_iff.mp (chart_plus.maps (disk2_subset hy))
    have h3 : ball 1 y 3 = 0 := by change amp (r y) * y 2 = _; rw [hy.1 2 (by decide), mul_zero]
    have h4 : ball 1 y 4 = 0 := by change amp (r y) * y 3 = _; rw [hy.1 3 (by decide), mul_zero]
    refine ⟨⟨?_, ?_⟩, hb.2⟩
    · intro j hj
      by_cases h : 5 ≤ j.val
      · exact hb.1.1 j h
      have h' : j = 3 ∨ j = 4 := by omega
      rcases h' with rfl | rfl
      · exact h3
      · exact h4
    · have hs := Round.sum hb.1
      rw [Round.u, Round.v, squareSum02, squareSum25, h3, h4] at hs
      rw [sq3]
      simpa using hs
  · intro hx
    have hs : x ∈ sphere 4 := by
      refine ⟨fun j hj => hx.1.1 j (by omega), ?_⟩
      have h := hx.1.2
      rw [sq3] at h
      rw [Round.add_uv, Round.u, Round.v, squareSum02, squareSum25, hx.1.1 3 (by decide),
        hx.1.1 4 (by decide)]
      simpa using h
    have hp := plus_iff.mpr ⟨hs, hx.2⟩
    have hd := inv_maps (by norm_num : (1 : ℝ)^2 = 1) hp
    have h2 : inv 1 x 2 = 0 := by change x 3 / _ = _; rw [hx.1.1 3 (by decide), zero_div]
    have h3 : inv 1 x 3 = 0 := by change x 4 / _ = _; rw [hx.1.1 4 (by decide), zero_div]
    refine ⟨inv 1 x, ⟨?_, ?_⟩, ball_inv (by norm_num) hp⟩
    · intro j hj
      by_cases h : 4 ≤ j.val
      · exact hd.1 j h
      have h' : j = 2 ∨ j = 3 := by omega
      rcases h' with rfl | rfl
      · exact h2
      · exact h3
    · have h := hd.2
      rw [sq4, h2, h3] at h
      rw [squareSum02]
      simpa using h

end Brunnian.Relative

