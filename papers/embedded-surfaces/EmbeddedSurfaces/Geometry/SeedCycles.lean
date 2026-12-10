import EmbeddedSurfaces.Geometry.SeedDisks

/-! Two geometric families of circles on the seed: the seam of each hole
and the boundary of its transverse disk. Horizontal circle-valued tests
recover the former and are constant on each transverse disk boundary. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed
namespace Cycles

def vector (z : Circle) : Plane := ((z:ℂ).re,(z:ℂ).im)

theorem vector_sq (z : Circle) : (vector z).1^2+(vector z).2^2=1 := by
  simpa [vector,Complex.normSq_apply,pow_two] using Circle.normSq_coe z

def circle (x y : ℝ) (h : x^2+y^2=1) : Circle :=
  ⟨⟨x,y⟩,Metric.mem_sphere.mpr (by simp [Complex.norm_def,Complex.normSq_mk,←sq,h])⟩

theorem vector_continuous : Continuous vector := by unfold vector; fun_prop

def holeCycle {g : ℕ} (i : Fin g) : C(Circle,surface g) where
  toFun z := ⟨(center i + (vector z).1,(vector z).2,0),by
    have h : hole i (center i + (vector z).1,(vector z).2)=0 := by simp [hole,vector_sq]
    change 0^2 - profile g (center i+(vector z).1,(vector z).2) = 0
    rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),h]; ring⟩
  continuous_toFun := by apply Continuous.subtype_mk; have := vector_continuous; fun_prop

def diskCycle {g : ℕ} (i : Fin g) : C(Circle,surface g) where
  toFun z := ⟨VerticalDisk.parametrization i (vector z),
    (VerticalDisk.meets_surface_iff i ⟨vector z,(vector_sq z).le⟩).2 (vector_sq z)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    let d : C(Circle,closedDisk) := ⟨fun z => ⟨vector z,(vector_sq z).le⟩,Continuous.subtype_mk vector_continuous _⟩
    exact (VerticalDisk.disk_embedding i).continuous.comp d.continuous

def clip (h x : ℝ) := max (-h) (min x h)
def capHeight (u : ℝ) := Real.sqrt (1-u^2)
def horizX {g : ℕ} (i : Fin g) (p : Plane) := clip 1 (p.1-center i)
def horizY {g : ℕ} (i : Fin g) (p : Plane) := clip (capHeight (p.1-center i)) p.2

private theorem clip_in {h x : ℝ} (hx : |x| ≤ h) : clip h x=x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx; simp [clip,min_eq_left hr,max_eq_right hl]

private theorem clip_zero (x : ℝ) : clip 0 x = 0 := by unfold clip; simp

theorem clip_abs {h x : ℝ} (h0 : 0 ≤ h) (hh : h ≤ |x|) : |clip h x|=h := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hh
    simp [clip,min_eq_right hh,max_eq_right (show -h ≤ h by linarith),abs_of_nonneg h0]
  · rw [abs_of_neg (lt_of_not_ge hx)] at hh
    have hl : x ≤ -h := by linarith
    simp [clip,min_eq_left (show x ≤ h by linarith),max_eq_left hl,abs_of_nonneg h0]

theorem surface_domain {g : ℕ} (p : surface g) : xy p.val ∈ domain g :=
  (profile_nonneg_iff _ _).mp ((sub_eq_zero.mp p.property : p.val.2.2^2 = _ ) ▸ sq_nonneg p.val.2.2)

private theorem horiz_sq {g : ℕ} (i : Fin g) (p : domain g) :
    (horizX i p.val)^2+(horizY i p.val)^2=1 := by
  let u := p.val.1-center i
  have hm := p.property.2 i
  change 0 ≤ u^2+p.val.2^2-1 at hm
  have hc : capHeight u ≤ |p.val.2| := Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by rw [sq_abs]; linarith⟩
  have hy := congrArg (fun b : ℝ => b^2) (clip_abs (Real.sqrt_nonneg _) hc)
  change |clip (capHeight u) p.val.2|^2 = _ at hy
  rw [sq_abs] at hy
  change (clip 1 u)^2+(clip (capHeight u) p.val.2)^2=1
  rw [hy]
  change (clip 1 u)^2+(Real.sqrt (1-u^2))^2=1
  by_cases hh : |u| ≤ 1
  · rw [clip_in hh,Real.sq_sqrt (by nlinarith [sq_abs u, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+|u| by positivity)])]; ring
  · have hg : 1 ≤ |u| := (lt_of_not_ge hh).le
    have ha := congrArg (fun b : ℝ => b^2) (clip_abs zero_le_one hg)
    change |clip 1 u|^2 = 1^2 at ha
    rw [sq_abs] at ha
    have hn : 1-u^2 ≤ 0 := by nlinarith [sq_abs u,sq_nonneg (|u|-1)]
    rw [ha,Real.sqrt_eq_zero_of_nonpos hn]; norm_num

def horizontal {g : ℕ} (i : Fin g) : C(surface g,Circle) where
  toFun p := circle (horizX i (xy p.val)) (horizY i (xy p.val)) (horiz_sq i ⟨_,surface_domain p⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (Complex.equivRealProdCLM.symm ∘ fun p : surface g => (horizX i (xy p.val),horizY i (xy p.val)))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    change Continuous (fun p : surface g => (horizX i (xy p.val),horizY i (xy p.val)))
    unfold horizX horizY xy clip capHeight; fun_prop

theorem gap {g : ℕ} {i j : Fin g} (h : i < j) : center i + 3 ≤ center j := by
  have H : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold center; linarith

private theorem horizontal_far {g : ℕ} (i : Fin g) (p : surface g) (a : ℝ)
    (h : (xy p.val).1 - center i ≤ -1 ∧ a = -1 ∨ 1 ≤ (xy p.val).1-center i ∧ a = 1) :
    ((horizontal i p : Circle) : ℂ) = ⟨a,0⟩ := by
  let u := (xy p.val).1-center i
  change (Complex.mk (clip 1 u) (clip (capHeight u) _)) = _
  rcases h with ⟨hl,rfl⟩ | ⟨hr,rfl⟩
  · change u ≤ -1 at hl
    have hh : 1-u^2 ≤ 0 := by nlinarith [sq_nonneg (u+1)]
    simp [clip,capHeight,Real.sqrt_eq_zero_of_nonpos hh,min_eq_left (show u ≤ 1 by linarith),max_eq_left hl]
  · change 1 ≤ u at hr
    have hh : 1-u^2 ≤ 0 := by nlinarith [sq_nonneg (u-1)]
    simp [clip,capHeight,Real.sqrt_eq_zero_of_nonpos hh,min_eq_right hr]

theorem horizontal_hole_self {g : ℕ} (i : Fin g) (z : Circle) : horizontal i (holeCycle i z)=z := by
  have hv := vector_sq z
  let x := (vector z).1
  let y := (vector z).2
  have hx : |x|≤1 := by rw [←abs_one,←sq_le_sq]; nlinarith [sq_nonneg y]
  have hc : capHeight x = |y| := by unfold capHeight; rw [show 1-x^2=y^2 by linarith,Real.sqrt_sq_eq_abs]
  apply Circle.ext
  change Complex.mk (clip 1 (center i+x-center i)) (clip (capHeight (center i+x-center i)) y) = _
  rw [add_sub_cancel_left,clip_in hx,hc,clip_in le_rfl]
  rfl

/-- Cross terms are literally constant maps; no basing choices are involved. -/
theorem horizontal_hole_other {g : ℕ} {i j : Fin g} (hne : i ≠ j) :
    ∃ c : Circle, ∀ z, horizontal i (holeCycle j z) = c := by
  refine ⟨horizontal i (holeCycle j 1),fun z => ?_⟩
  apply Circle.ext
  have bounds (q : Circle) : |(vector q).1| ≤ 1 := by
    rw [← abs_one,←sq_le_sq]; nlinarith [sq_nonneg (vector q).2,vector_sq q]
  rcases lt_or_gt_of_ne hne with h | h
  · have f (q : Circle) := horizontal_far i (holeCycle j q) 1 (Or.inr ⟨by
      change 1 ≤ center j+(vector q).1-center i
      linarith [(abs_le.mp (bounds q)).1,gap h],rfl⟩)
    exact (f z).trans (f 1).symm
  · have f (q : Circle) := horizontal_far i (holeCycle j q) (-1) (Or.inl ⟨by
      change center j+(vector q).1-center i ≤ -1
      linarith [(abs_le.mp (bounds q)).2,gap h],rfl⟩)
    exact (f z).trans (f 1).symm

theorem horizontal_disk {g : ℕ} (i j : Fin g) : ∃ c : Circle, ∀ z, horizontal i (diskCycle j z) = c := by
  refine ⟨horizontal i (diskCycle j 1),fun z => ?_⟩
  apply Circle.ext
  rcases lt_trichotomy i j with h | rfl | h
  · have f (q : Circle) := horizontal_far i (diskCycle j q) 1 (Or.inr ⟨by
      change 1 ≤ center j-center i; linarith [gap h],rfl⟩)
    exact (f z).trans (f 1).symm
  · have f (q : Circle) : ((horizontal i (diskCycle i q) : Circle) : ℂ) = ⟨0,1⟩ := by
      have h : 1 ≤ VerticalDisk.ordinate i (vector q).1 := by
        unfold VerticalDisk.ordinate
        have hh := VerticalDisk.parameter_bound (w := vector q) ((vector_sq q).le : vector q ∈ closedDisk)
        exact le_add_of_nonneg_right (mul_nonneg (by linarith) (VerticalDisk.width_pos i).le)
      change Complex.mk (clip 1 (center i-center i)) (clip (capHeight (center i-center i)) (VerticalDisk.ordinate i (vector q).1)) = _
      simp [capHeight,clip,min_eq_right h]
    exact (f z).trans (f 1).symm
  · have f (q : Circle) := horizontal_far i (diskCycle j q) (-1) (Or.inl ⟨by
      change center j-center i ≤ -1; linarith [gap h],rfl⟩)
    exact (f z).trans (f 1).symm

end Cycles
end EmbeddedSurfaces.Geometry.Seed
