import EmbeddedSurfaces.Geometry.SeedPlanar
import Mathlib.Analysis.Convex.PathConnected

/-! Paths on the two sheets and in the two complementary domains of the
equatorial seed. All holes have their centers on the positive horizontal axis. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed

private theorem center_large {g : ℕ} (i : Fin g) : 3 ≤ center i := by
  unfold center; have := Nat.cast_nonneg (α := ℝ) i.val; linarith

private theorem origin_inside (g : ℕ) : 0 < profile g (0,0) := by
  apply (profile_pos_iff _ _).mpr
  constructor
  · simp [outer,sq_pos_of_pos (radius_pos g)]
  · intro i
    simp only [hole,zero_sub,neg_sq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    nlinarith [center_large i,sq_nonneg (center i-1)]

private def rnorm (p : Plane) := Real.sqrt (p.1^2+p.2^2)
private def east (p : Plane) (t : ℝ) := (1-t)*p.1-t*rnorm p
private def north (p : Plane) (t : ℝ) := Real.sqrt ((rnorm p)^2-(east p t)^2)
private def turnLeft (p : Plane) (t : ℝ) : Plane :=
  (east p t, if 0 ≤ p.2 then north p t else -north p t)

private theorem rnorm_sq (p : Plane) : (rnorm p)^2 = p.1^2+p.2^2 := Real.sq_sqrt (by positivity)
private theorem turn_start (p : Plane) : turnLeft p 0 = p := by
  have hh : (rnorm p)^2-p.1^2=p.2^2 := by rw [rnorm_sq]; ring
  by_cases hs : 0 ≤ p.2
  · simp [turnLeft,east,north,hh,hs,Real.sqrt_sq_eq_abs,abs_of_nonneg hs]
  · simp [turnLeft,east,north,hh,hs,Real.sqrt_sq_eq_abs,abs_of_neg (lt_of_not_ge hs)]

private theorem turn_end (p : Plane) : turnLeft p 1 = (-rnorm p,0) := by
  simp [turnLeft,north,east]

private theorem turn_bounds (p : Plane) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (turnLeft p t).1 ≤ p.1 ∧ (turnLeft p t).1^2+(turnLeft p t).2^2=p.1^2+p.2^2 := by
  have h := rnorm_sq p
  have hpos : 0 ≤ rnorm p := Real.sqrt_nonneg _
  have ha : |p.1| ≤ rnorm p := by
    rw [← abs_of_nonneg hpos, ← sq_le_sq]; nlinarith [sq_nonneg p.2]
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have hle : east p t ≤ p.1 := by unfold east; nlinarith [mul_nonneg ht.1 (show 0 ≤ p.1+rnorm p by linarith)]
  have hlo : -rnorm p ≤ east p t := by
    unfold east; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ p.1+rnorm p by linarith)]
  have hsq := sq_le_sq' hlo (hle.trans hu)
  have he := Real.sq_sqrt (sub_nonneg.mpr hsq)
  refine ⟨hle,?_⟩
  by_cases hy : 0 ≤ p.2
  · simp [turnLeft,north,hy]; nlinarith
  · simp [turnLeft,north,hy]; nlinarith

private theorem turn_continuous (p : Plane) : Continuous (turnLeft p) := by
  have he : Continuous (east p) := by unfold east; fun_prop
  have hn : Continuous (north p) := Real.continuous_sqrt.comp (continuous_const.sub (he.pow 2))
  change Continuous (fun t => (east p t,if 0 ≤ p.2 then north p t else -north p t))
  by_cases hy : 0 ≤ p.2
  · simpa only [if_pos hy] using he.prodMk hn
  · simpa only [if_neg hy,Pi.neg_apply] using he.prodMk hn.neg

/-- Moving left around a circle only increases distance from each hole.
Moving from the negative real axis to the origin preserves a unit clearance. -/
private theorem planar_to_origin (g : ℕ) (s : Set Plane) (p : Plane)
    (hs : ∀ q, outer g p ≤ outer g q → (∀ i : Fin g, min 1 (hole i p) ≤ hole i q) → q ∈ s) :
    JoinedIn s p (0,0) := by
  apply JoinedIn.trans (y := (-rnorm p,0))
  · apply JoinedIn.ofLine (f := turnLeft p) _ (turn_start p) (turn_end p)
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨hx,he⟩ := turn_bounds p ht
      apply hs
      · unfold outer; linarith
      · intro i
        apply (min_le_right ..).trans
        unfold hole
        nlinarith [mul_le_mul_of_nonneg_right hx (center_pos i).le]
    · exact (turn_continuous p).continuousOn
  · apply JoinedIn.ofLine (f := fun t => (-(1-t)*rnorm p, (0:ℝ))) (by fun_prop) (by simp) (by simp)
    rintro _ ⟨t,ht,rfl⟩
    have hr : 0 ≤ rnorm p := Real.sqrt_nonneg _
    have hv : 0 ≤ (1-t)*rnorm p := mul_nonneg (sub_nonneg.mpr ht.2) hr
    have hb : (1-t)*rnorm p ≤ rnorm p := by nlinarith [mul_nonneg ht.1 hr]
    have hsq : ((1-t)*rnorm p)^2 ≤ (rnorm p)^2 := sq_le_sq' (by linarith) hb
    apply hs
    · unfold outer
      dsimp only
      rw [neg_mul,neg_sq] 
      nlinarith [rnorm_sq p]
    · intro i
      apply (min_le_left ..).trans
      unfold hole
      dsimp only
      nlinarith [center_large i,sq_nonneg ((-(1-t)*rnorm p-center i)+1)]

theorem domain_pathConnected (g : ℕ) : IsPathConnected (domain g) := by
  refine ⟨(0,0),(profile_nonneg_iff g _).mp (origin_inside g).le,?_⟩
  intro p hp
  apply JoinedIn.symm
  apply planar_to_origin
  intro q ho hi
  exact ⟨hp.1.trans ho,fun i => (le_min zero_le_one (hp.2 i)).trans (hi i)⟩

theorem positive_profile_pathConnected (g : ℕ) : IsPathConnected {p | 0 < profile g p} := by
  refine ⟨(0,0),origin_inside g,?_⟩
  intro p hp
  obtain ⟨h₁,h₂⟩ := (profile_pos_iff g p).mp hp
  apply JoinedIn.symm
  apply planar_to_origin
  intro q ho hi
  exact (profile_pos_iff g q).2 ⟨h₁.trans_le ho,fun i => (lt_min one_pos (h₂ i)).trans_le (hi i)⟩

theorem surface_pathConnected (g : ℕ) : IsPathConnected (surface g) := by
  have hp := (profile_smooth g).continuous
  rw [surface_sheets]
  apply IsPathConnected.union
  · exact (domain_pathConnected g).image (show Continuous (upper g) by unfold upper point; fun_prop)
  · exact (domain_pathConnected g).image (show Continuous (lower g) by unfold lower point; fun_prop)
  · let b : Plane := (-radius g,0)
    have h : profile g b = 0 := by simp [profile,outer,b]
    have hm := (profile_nonneg_iff g b).mp h.ge
    exact ⟨upper g b,⟨b,hm,rfl⟩,⟨b,hm,by simp [lower,upper,h]⟩⟩

theorem inside_pathConnected (g : ℕ) : IsPathConnected {v | level g v < 0} := by
  refine ⟨(0,0,0),by simpa [level,xy] using origin_inside g,?_⟩
  intro p hp
  have h : p.2.2^2 < profile g (xy p) := sub_neg.mp hp
  have j := (positive_profile_pathConnected g).joinedIn (0,0) (origin_inside g)
    (xy p) ((sq_nonneg _).trans_lt h)
  have hmap : JoinedIn {v | level g v < 0} (point (0,0) 0) (point (xy p) 0) := by
    refine ⟨j.somePath.map (show Continuous (fun q : Plane => point q 0) by unfold point; fun_prop),?_⟩
    intro t
    change (0:ℝ)^2-profile g (j.somePath t) < 0
    have h₁ : 0 < profile g (j.somePath t) := j.somePath_mem t
    linarith
  apply hmap.trans
  apply JoinedIn.ofLine (f := fun t => point (xy p) (t*p.2.2)) (by unfold point; fun_prop) (by simp) (by simp [point,xy])
  rintro _ ⟨t,ht,rfl⟩
  change (t*p.2.2)^2 - profile g (xy p) < 0
  have hs : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.2]
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg p.2.2)]

private theorem height_bound (g : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ p, profile g p < B^2 := by
  obtain ⟨b,hb⟩ := (domain_compact g).bddAbove_image (profile_smooth g).continuous.continuousOn
  refine ⟨|b|+1,by positivity,fun p => ?_⟩
  by_cases hm : p ∈ domain g
  · have hb' := hb (mem_image_of_mem (profile g) hm)
    have h := le_abs_self b
    nlinarith [sq_nonneg |b|,abs_nonneg b]
  · have h := not_le.mp (mt (profile_nonneg_iff g p).mp hm)
    exact h.trans (sq_pos_of_pos (by positivity))

private def far (g : ℕ) : Plane := (-radius g-1,0)

private theorem far_negative (g : ℕ) : profile g (far g) < 0 := by
  apply not_le.mp
  intro h
  have h' := ((profile_nonneg_iff g _).1 h).1
  change 0 ≤ (radius g)^2 - (-radius g-1)^2 - 0^2 at h'
  nlinarith [radius_pos g]

/-- The outside is joined through a high horizontal plane (or a low one)
and a vertical line beyond the outer disk. -/
theorem outside_pathConnected (g : ℕ) : IsPathConnected {v | 0 < level g v} := by
  obtain ⟨B,hB,hmax⟩ := height_bound g
  let b := far g
  have hf : profile g b < 0 := far_negative g
  refine ⟨point b 0,by change 0 < (0:ℝ)^2-profile g b; linarith,?_⟩
  intro p hp
  let H := max B |p.2.2|
  have hH : 0 < H := hB.trans_le (le_max_left ..)
  have hbnd (q : Plane) : profile g q < H^2 :=
    (hmax q).trans_le (sq_le_sq' (by linarith) (le_max_left ..))
  let z := if 0 ≤ p.2.2 then H else -H
  have hz : z^2 = H^2 := by by_cases h : 0 ≤ p.2.2 <;> simp [z,h]
  have j₁ : JoinedIn {v | 0 < level g v} (point b 0) (point b z) := by
    apply JoinedIn.ofLine (f := fun t => point b (t*z)) (by unfold point; fun_prop) (by simp) (by simp)
    rintro _ ⟨t,ht,rfl⟩
    change 0 < (t*z)^2-profile g b; linarith [sq_nonneg (t*z)]
  have j₂ : JoinedIn {v | 0 < level g v} (point b z) (point (xy p) z) := by
    refine ⟨(Path.segment b (xy p)).map (show Continuous (fun v : Plane => point v z) by unfold point; fun_prop),?_⟩
    intro t
    change 0 < z^2-profile g (Path.segment b (xy p) t)
    rw [hz]; linarith [hbnd (Path.segment b (xy p) t)]
  apply (j₁.trans j₂).trans
  apply JoinedIn.ofLine (f := fun t => point (xy p) ((1-t)*z+t*p.2.2)) (by unfold point; fun_prop)
    (by simp) (by simp [point,xy])
  rintro _ ⟨t,ht,rfl⟩
  have hp' : profile g (xy p) < p.2.2^2 := sub_pos.mp hp
  change 0 < ((1-t)*z+t*p.2.2)^2-profile g (xy p)
  have habs : |p.2.2| ≤ H := le_max_right .. 
  by_cases hsign : 0 ≤ p.2.2
  · rw [abs_of_nonneg hsign] at habs
    have hle : p.2.2 ≤ (1-t)*z+t*p.2.2 := by
      dsimp [z]; rw [if_pos hsign]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr habs)]
    linarith [sq_le_sq' (a := p.2.2) (b := (1-t)*z+t*p.2.2) (by linarith) hle]
  · have hneg := (lt_of_not_ge hsign).le
    rw [abs_of_nonpos hneg] at habs
    have hle : (1-t)*z+t*p.2.2 ≤ p.2.2 := by
      dsimp [z]; rw [if_neg hsign]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr habs)]
    have hsq := sq_le_sq' (a := -p.2.2) (b := -((1-t)*z+t*p.2.2)) (by linarith) (by linarith)
    nlinarith

end EmbeddedSurfaces.Geometry.Seed
