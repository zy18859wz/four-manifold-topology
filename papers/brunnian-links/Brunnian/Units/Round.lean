module

public import Brunnian.Partner.Affine
public import Brunnian.Units.Tubed
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Product decomposition of the round four-sphere

Write a point as (u,v) in ℝ² × ℝ³. At the common face of the handle and
cap, the two radii are 4/5 and 3/5 respectively. The parametrizations and
their inverses are given on actual subsets of the round sphere. The core
of the cap is fixed pointwise.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits.Round
open Set Function
open scoped ContDiff

def u (x : V) := squareSum 0 2 x
def v (x : V) := squareSum 2 5 x

def scale (a b : ℝ) (x : V) : V := fun j => if j.val < 2 then a * x j else b * x j

def h (x : V) := scale (√(1 - 9/25 * v x)) (3/5) x
def k (x : V) := scale (4/5) (√(1 - 16/25 * u x)) x

def hi (y : V) := scale (√(u y))⁻¹ (5/3) y
def ki (y : V) := scale (5/4) (√(v y))⁻¹ y

def wide : Region := {x ∈ sphere 4 | 16/25 ≤ u x}
def thin : Region := {x ∈ sphere 4 | u x ≤ 16/25}

variable {x y : V}

theorem u_nonneg (x : V) : 0 ≤ u x := by rw [u, squareSum02]; positivity
theorem v_nonneg (x : V) : 0 ≤ v x := by rw [v, squareSum25]; positivity

theorem add_uv (x : V) : squareSum 0 5 x = u x + v x := by
  rw [u, v, squareSum02, squareSum25]
  norm_num [squareSum, Fin.sum_univ_succ]
  ring

theorem sum (hy : y ∈ sphere 4) : u y + v y = 1 := (add_uv y).symm.trans hy.2

theorem scale_scale (a b c d : ℝ) (x : V) :
    scale a b (scale c d x) = scale (a*c) (b*d) x := by
  funext j
  simp only [scale]
  split_ifs <;> ring

@[simp] theorem scale_one (x : V) : scale 1 1 x = x := by funext j; simp [scale]

theorem scale_u (a b : ℝ) (x : V) : u (scale a b x) = a^2 * u x := by
  simp only [u, squareSum02]
  norm_num [scale]
  ring

theorem scale_v (a b : ℝ) (x : V) : v (scale a b x) = b^2 * v x := by
  simp only [v, squareSum25]
  norm_num [scale]
  ring

theorem scale_plane (a b : ℝ) (hx : x ∈ plane 5) : scale a b x ∈ plane 5 := by
  intro j hj
  simp [scale, hx j hj]

theorem h_rad (hx : x ∈ handle) : 0 < 1 - 9/25 * v x := by
  have t : v x ≤ 1 := hx.2.2
  linarith

theorem k_rad (hx : x ∈ cap) : 0 < 1 - 16/25 * u x := by
  have t : u x ≤ 1 := hx.2.1
  linarith

theorem hu (hx : x ∈ handle) : u (h x) = 1 - 9/25 * v x := by
  rw [h, scale_u, Real.sq_sqrt (h_rad hx).le, show u x = 1 from hx.2.1, mul_one]

theorem hv (x : V) : v (h x) = 9/25 * v x := by rw [h, scale_v]; ring

theorem ku (x : V) : u (k x) = 16/25 * u x := by rw [k, scale_u]; ring

theorem kv (hx : x ∈ cap) : v (k x) = 1 - 16/25 * u x := by
  rw [k, scale_v, Real.sq_sqrt (k_rad hx).le, show v x = 1 from hx.2.2, mul_one]

theorem h_maps : MapsTo h handle wide := by
  intro x hx
  have t : v x ≤ 1 := hx.2.2
  refine ⟨⟨scale_plane _ _ hx.1, ?_⟩, ?_⟩
  · change squareSum 0 5 (h x) = 1
    rw [add_uv, hu hx, hv]; ring
  · rw [hu hx]; linarith

theorem k_maps : MapsTo k cap thin := by
  intro x hx
  have t : u x ≤ 1 := hx.2.1
  refine ⟨⟨scale_plane _ _ hx.1, ?_⟩, ?_⟩
  · change squareSum 0 5 (k x) = 1
    rw [add_uv, ku, kv hx]; ring
  · rw [ku]; linarith

theorem hi_h (hx : x ∈ handle) : hi (h x) = x := by
  rw [hi, hu hx, h, scale_scale, inv_mul_cancel₀ (Real.sqrt_pos.mpr (h_rad hx)).ne',
    show (5/3 : ℝ) * (3/5) = 1 by norm_num, scale_one]

theorem ki_k (hx : x ∈ cap) : ki (k x) = x := by
  rw [ki, kv hx, k, scale_scale, inv_mul_cancel₀ (Real.sqrt_pos.mpr (k_rad hx)).ne',
    show (5/4 : ℝ) * (4/5) = 1 by norm_num, scale_one]

theorem u_pos (hy : y ∈ wide) : 0 < u y := lt_of_lt_of_le (by norm_num) hy.2
theorem v_pos (hy : y ∈ thin) : 0 < v y := by linarith [sum hy.1, hy.2]

theorem hi_maps : MapsTo hi wide handle := by
  intro y hy
  refine ⟨scale_plane _ _ hy.1.1, ?_, ?_⟩
  · change u (hi y) = 1
    rw [hi, scale_u, inv_pow, Real.sq_sqrt (u_pos hy).le, inv_mul_cancel₀ (u_pos hy).ne']
  · change v (hi y) ≤ 1
    rw [hi, scale_v]; linarith [sum hy.1, hy.2]

theorem ki_maps : MapsTo ki thin cap := by
  intro y hy
  refine ⟨scale_plane _ _ hy.1.1, ?_, ?_⟩
  · change u (ki y) ≤ 1
    rw [ki, scale_u]; linarith [hy.2]
  · change v (ki y) = 1
    rw [ki, scale_v, inv_pow, Real.sq_sqrt (v_pos hy).le, inv_mul_cancel₀ (v_pos hy).ne']

theorem h_hi (hy : y ∈ wide) : h (hi y) = y := by
  have t : 1 - 9/25 * v (hi y) = u y := by rw [hi, scale_v]; linarith [sum hy.1]
  rw [h, t, hi, scale_scale, mul_inv_cancel₀ (Real.sqrt_pos.mpr (u_pos hy)).ne',
    show (3/5 : ℝ) * (5/3) = 1 by norm_num, scale_one]

theorem k_ki (hy : y ∈ thin) : k (ki y) = y := by
  have t : 1 - 16/25 * u (ki y) = v y := by rw [ki, scale_u]; linarith [sum hy.1]
  rw [k, t, ki, scale_scale, mul_inv_cancel₀ (Real.sqrt_pos.mpr (v_pos hy)).ne',
    show (4/5 : ℝ) * (5/4) = 1 by norm_num, scale_one]

theorem smooth_scale {a b : V → ℝ} {X : Region} (ha : SmoothOn a X) (hb : SmoothOn b X) :
    SmoothOn (fun x => scale (a x) (b x) x) X := by
  intro x hx
  obtain ⟨U, hU, hu, f, hf, he⟩ := ha x hx
  obtain ⟨W, hW, hw, g, hg, hd⟩ := hb x hx
  refine ⟨U ∩ W, hU.inter hW, ⟨hu,hw⟩, fun y => scale (f y) (g y) y, ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro j
    by_cases h : j.val < 2
    · simp only [scale, h, ↓reduceIte]
      exact (hf.mono inter_subset_left).mul (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) j).contDiffOn
    · simp only [scale, h, ↓reduceIte]
      exact (hg.mono inter_subset_right).mul (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) j).contDiffOn
  · intro y hy
    dsimp only
    rw [he ⟨hy.1,hy.2.1⟩, hd ⟨hy.1,hy.2.2⟩]

theorem smooth_root {f : V → ℝ} {X : Region} (h : ContDiff ℝ ∞ f)
    (hp : ∀ x ∈ X, 0 < f x) :
    SmoothOn (fun x => √(f x)) X ∧ SmoothOn (fun x => (√(f x))⁻¹) X := by
  let U := {x | 0 < f x}
  have hu : IsOpen U := isOpen_lt continuous_const h.continuous
  have hr : ContDiffOn ℝ ∞ (fun x => √(f x)) U :=
    h.contDiffOn.sqrt (fun z hx => (show 0 < f z from hx).ne')
  have hi : ContDiffOn ℝ ∞ (fun x => (√(f x))⁻¹) U :=
    hr.inv (fun _ hx => (Real.sqrt_pos.mpr hx).ne')
  exact ⟨fun x hx => ⟨U, hu, hp x hx, _, hr, fun _ _ => rfl⟩,
    fun x hx => ⟨U, hu, hp x hx, _, hi, fun _ _ => rfl⟩⟩

theorem smooth_u : ContDiff ℝ ∞ u := by unfold u; simp only [squareSum02]; fun_prop
theorem smooth_v : ContDiff ℝ ∞ v := by unfold v; simp only [squareSum25]; fun_prop

theorem smooth_h : SmoothOn h handle :=
  smooth_scale (smooth_root (contDiff_const.sub (contDiff_const.mul smooth_v))
    (fun _ hx => h_rad hx)).1 (.of_contDiff contDiff_const)

theorem smooth_k : SmoothOn k cap :=
  smooth_scale (.of_contDiff contDiff_const) (smooth_root
    (contDiff_const.sub (contDiff_const.mul smooth_u)) (fun _ hx => k_rad hx)).1

theorem smooth_hi : SmoothOn hi wide :=
  smooth_scale (smooth_root smooth_u (fun _ hy => u_pos hy)).2 (.of_contDiff contDiff_const)

theorem smooth_ki : SmoothOn ki thin :=
  smooth_scale (.of_contDiff contDiff_const) (smooth_root smooth_v (fun _ hy => v_pos hy)).2

theorem h_diff : IsDiff h handle wide :=
  ⟨⟨h_maps, smooth_h, hi, fun _ hx => hi_h hx, smooth_hi.mono h_maps.image_subset⟩,
    fun y hy => ⟨hi y, hi_maps hy, h_hi hy⟩⟩

theorem k_diff : IsDiff k cap thin :=
  ⟨⟨k_maps, smooth_k, ki, fun _ hx => ki_k hx, smooth_ki.mono k_maps.image_subset⟩,
    fun y hy => ⟨ki y, ki_maps hy, k_ki hy⟩⟩

theorem h_emb : IsEmb h handle (sphere 4) :=
  h_diff.toIsEmb.restrict Subset.rfl (fun _ hx => (h_maps hx).1)

theorem k_emb : IsEmb k cap (sphere 4) :=
  k_diff.toIsEmb.restrict Subset.rfl (fun _ hx => (k_maps hx).1)

theorem seam_agree (hx : x ∈ seam) : h x = k x := by
  have hv : v x = 1 := hx.2.2
  have hu : u x = 1 := hx.2.1
  rw [h, k, hu, hv, show (1 - 9/25 * 1 : ℝ) = (4/5)^2 by norm_num,
    show (1 - 16/25 * 1 : ℝ) = (3/5)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4/5),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/5)]

theorem k_core (hx : x ∈ belt) : k x = x := by
  have hu : u x = 0 := by simp [u, squareSum02, hx.2.1, hx.2.2]
  funext j
  by_cases h : j.val < 2
  · have hz : x j = 0 := by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact hx.2.1
      · exact hx.2.2
    simp [k, scale, h, hz]
  · simp [k, scale, h, hu]

theorem k_belt : k '' belt = belt := by
  rw [image_congr (show EqOn k id belt from fun _ hx => k_core hx), image_id]

theorem cover : h '' handle ∪ k '' cap = sphere 4 := by
  rw [h_diff.image, k_diff.image]
  exact Subset.antisymm (union_subset (fun _ h => h.1) (fun _ h => h.1))
    (fun x hx => (le_total (16/25 : ℝ) (u x)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩))

theorem overlap : h '' handle ∩ k '' cap = h '' seam := by
  refine Subset.antisymm ?_ (subset_inter (image_mono seam_subset_handle) ?_)
  · rintro _ ⟨⟨x,hx,rfl⟩, hk⟩
    rw [k_diff.image] at hk
    have ht := hk.2
    rw [hu hx] at ht
    have he : v x = 1 := le_antisymm hx.2.2 (by linarith)
    exact ⟨x, ⟨hx.1,hx.2.1,he⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x, seam_subset_cap hx, (seam_agree hx).symm⟩

theorem outside_region {A X Y : Region} {f : V → V} (e : IsEmb f A X)
    (cover : f '' A ∪ Y = X) (meet : f '' A ∩ Y = f '' bd4 A) :
    Y = X \ f '' int4 A := by
  refine Subset.antisymm (fun x hx => ⟨cover.le (Or.inr hx), ?_⟩) ?_
  · rintro ⟨a, ha, rfl⟩
    have he := meet.le ⟨⟨a,inside_subset ha,rfl⟩, hx⟩
    obtain ⟨b,hb,h⟩ := he
    exact hb.2 (e.inj hb.1 (inside_subset ha) h ▸ ha)
  · intro x hx
    rcases cover.ge hx.1 with ⟨a,ha,rfl⟩ | h
    · exact (meet.ge ⟨a, ⟨ha, fun hi => hx.2 ⟨a,hi,rfl⟩⟩, rfl⟩).2
    · exact h

theorem cap_cut (std : HandleFacts) : IsDiff k cap (sphere 4 \ h '' int4 handle) :=
  k_emb.on_image Subset.rfl (outside_region h_emb cover (by rw [std.boundary]; exact overlap))

theorem handle_cut (face : bd4 cap = seam) : IsDiff h handle (sphere 4 \ k '' int4 cap) := by
  have same : h '' seam = k '' seam := image_congr (fun _ hx => seam_agree hx)
  exact h_emb.on_image Subset.rfl (outside_region k_emb (by rw [union_comm, cover])
    (by rw [inter_comm, overlap, same, face]))

theorem belt_inside (face : bd4 cap = seam) : belt ⊆ int4 cap := by
  intro x hx
  by_contra hn
  have hs : x ∈ seam := face.le ⟨hx.1,hn⟩
  have hz : squareSum 0 2 x = 0 := by simp [squareSum02, hx.2.1, hx.2.2]
  exact zero_ne_one (hz.symm.trans hs.2.1)

theorem belt_sphere : belt ⊆ sphere 4 :=
  k_belt ▸ ((image_mono belt_subset_cap).trans k_emb.maps.image_subset : k '' belt ⊆ sphere 4)

end Brunnian.KnotUnits.Round
