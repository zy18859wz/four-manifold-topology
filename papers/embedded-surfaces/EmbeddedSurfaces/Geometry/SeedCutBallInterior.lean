import EmbeddedSurfaces.Geometry.SeedCutBallColumns

/-! On the interior of the opened planar disk the actual height of the
solid is positive. Both copies of each disk have their feet on its perimeter. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
open Stretch

private theorem shifted_cap {g : ℕ} {x y : ℝ} {u : Fin g → Bank}
    (hy : y≤2) (v : ∀ i, Valid (center i) x y (u i)) :
    capHeight g (allShift x y u) = capHeight g x := by
  by_cases h : ∃ i : Fin g, near x i
  · obtain ⟨i,hi⟩ := h
    rw [cap_flat i ((allShift_near hy v i).mpr hi).le,cap_flat i hi.le]
  push Not at h; rw [allShift_none h]

private theorem strict_coordinates {g : ℕ} (q : floor g) (h : ‖(floorDisk g q).val‖<1) :
    let z := flattened g q.val.1.val.1 q.val.1.val.2
    let X := allShift q.val.1.val.1 z q.val.2
    |z|<capHeight g X ∧ ∀ i : Fin g, z<notch |X-center i| := by
  have k := strict_of_interior ((openEquiv g) ((capEquiv g) q)) h
  dsimp only
  exact ⟨abs_lt.mpr ⟨k.2.1,(lt_top.mp k.2.2).1⟩,(lt_top.mp k.2.2).2⟩

theorem verticalHeight_pos {g : ℕ} (q : floor g) (h : ‖(floorDisk g q).val‖<1) :
    0<verticalHeight g q := by
  obtain ⟨absY,notches⟩ := strict_coordinates q h
  rcases q with ⟨⟨⟨⟨x,y⟩,hm⟩,u⟩,vc⟩
  let z := flattened g x y
  have cm := (capped_mem g x y u).mpr ⟨hm,vc⟩
  obtain ⟨hx,hz,vs⟩ := cm
  change |z|<capHeight g (allShift x z u) at absY
  change ∀ i : Fin g, z<notch |allShift x z u-center i| at notches
  have hz₂ : z≤2 := (le_abs_self z).trans (hz.trans (min_le_left ..))
  have v (j : Fin g) : Valid (center j) x z (u j) := (vs j).2
  rw [shifted_cap hz₂ v] at absY
  apply Real.sqrt_pos.mpr
  apply (profile_pos_iff g (x,y)).mpr
  refine ⟨flat_strict hx absY,fun i => (hm.2 i).lt_of_ne (fun he => ?_)⟩
  have eqn : (x-center i)^2+y^2-1=0 := he.symm
  have hy : |y|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; nlinarith [sq_nonneg (x-center i)])
  have hx' : |x-center i|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; nlinarith [sq_nonneg y])
  have hi : near x i := (lt_of_le_of_lt hx' (by norm_num))
  have zz : z=y := flat_fixed hy
  have n := notches i
  rw [allShift_single hi] at n
  exact n.ne (boundary_notch hz₂ (v i) (by rw [zz]; exact eqn))

theorem slit_boundary {g : ℕ} (q : floor g) (i : Fin g) (hx : q.val.1.val.1=center i)
    (hy : 1≤q.val.1.val.2) : ‖(floorDisk g q).val‖=1 := by
  have hle : ‖(floorDisk g q).val‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using (floorDisk g q).property
  apply hle.antisymm
  by_contra! hn
  have notches := (strict_coordinates q hn).2
  rcases q with ⟨⟨⟨⟨x,y⟩,hm⟩,u⟩,vc⟩
  change x=center i at hx; subst x
  let z := flattened g (center i) y
  obtain ⟨_,hz,v⟩ := (capped_mem g (center i) y u).mpr ⟨hm,vc⟩
  change 1≤y at hy
  have hi : near (center i) i := by simp [near]
  have nz := notches i
  change z<notch |allShift (center i) z u-center i| at nz
  rw [allShift_single hi] at nz
  have hz₂ : z≤2 := (le_abs_self z).trans (hz.trans (min_le_left ..))
  have h1 : height z=1 := (height_flat ..).trans (height_one hy)
  have z₁ : 1≤z := by unfold height at h1; grind
  exact nz.ne (bank_notch hz₂ (v i).2 z₁)

theorem face_floor_boundary {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    ‖(floorDisk g (planarPoint (face i b w))).val‖=1 := by
  have hh := (VerticalDisk.range_eq_slice i ▸ (show VerticalDisk.diskMap i w ∈ range (VerticalDisk.diskMap i) from ⟨w,rfl⟩)).2
  exact slit_boundary _ i hh.1 hh.2

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.verticalHeight_pos
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.face_floor_boundary
