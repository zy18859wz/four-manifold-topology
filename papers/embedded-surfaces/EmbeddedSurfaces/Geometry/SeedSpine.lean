import EmbeddedSurfaces.Geometry.SeedDouble
import Mathlib.Topology.Homotopy.Equiv

/-! A strong deformation retraction to the explicit planar graph consisting
of all unit hole circles and the intervening portions of the horizontal
axis. The same graph is a spine of the solid level region. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed

private def cap (j : ℕ) (x : ℝ) := Real.sqrt (1-(x-3*((j:ℝ)+1))^2)
def envelope : ℕ → ℝ → ℝ
  | 0, _ => 0
  | g+1, x => max (envelope g x) (cap g x)

theorem envelope_continuous (g : ℕ) : Continuous (envelope g) := by
  induction g with
  | zero => exact continuous_const
  | succ g ih => exact ih.max (show Continuous (cap g) by unfold cap; fun_prop)

private theorem env_nonneg (g : ℕ) (x : ℝ) : 0 ≤ envelope g x := by
  induction g with
  | zero => rfl
  | succ g h => exact h.trans (le_max_left ..)

private theorem cap_le_env {g : ℕ} (i : Fin g) (x : ℝ) : cap i.val x ≤ envelope g x := by
  induction g with
  | zero => exact i.elim0
  | succ g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_max_right .. 
    · exact (ih j).trans (le_max_left ..)

private theorem envelope_entry (g : ℕ) (x : ℝ) :
    envelope g x = 0 ∨ ∃ i : Fin g, envelope g x = cap i.val x := by
  induction g with
  | zero => exact Or.inl rfl
  | succ g ih =>
    by_cases h : cap g x ≤ envelope g x
    · rw [envelope,max_eq_left h]
      rcases ih with h | ⟨i,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i.castSucc,h⟩
    · exact Or.inr ⟨Fin.last g, max_eq_right (le_of_not_ge h)⟩

theorem holes_iff (g : ℕ) (x y : ℝ) : (∀ i : Fin g, 0 ≤ hole i (x,y)) ↔ envelope g x ≤ |y| := by
  have hh (i : Fin g) : 0 ≤ hole i (x,y) ↔ cap i.val x ≤ |y| := by
    rw [cap,Real.sqrt_le_iff, and_iff_right (abs_nonneg _),sq_abs]
    unfold hole center
    dsimp only
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    rcases envelope_entry g x with H|⟨i,H⟩
    · rw [H]; exact abs_nonneg _
    · rw [H]; exact (hh i).mp (h i)
  · intro h i; exact (hh i).mpr ((cap_le_env i x).trans h)

/-- Upper and lower graphs of the largest semicircle height, joined along
the horizontal segments between consecutive unit disks. -/
def spine (g : ℕ) : Set Plane := {p | p ∈ domain g ∧ |p.2| = envelope g p.1}

private theorem hole_eq_cap {g : ℕ} (i : Fin g) {p : Plane} (h : hole i p = 0) :
    |p.2| = cap i.val p.1 := by
  have hh : 1-(p.1-3*((i.val:ℝ)+1))^2 = p.2^2 := by unfold hole center at h; linarith
  rw [cap,hh,Real.sqrt_sq_eq_abs]

theorem spine_description (g : ℕ) (p : Plane) :
    p ∈ spine g ↔ (p.2 = 0 ∧ p ∈ domain g) ∨ ∃ i : Fin g, hole i p = 0 := by
  constructor
  · rintro ⟨hm,he⟩
    by_cases hy : p.2 = 0
    · exact Or.inl ⟨hy,hm⟩
    · right
      rcases envelope_entry g p.1 with h | ⟨i,h⟩
      · exact False.elim ((abs_ne_zero.mpr hy) (he.trans h))
      · refine ⟨i,?_⟩
        have hcap : 0 < cap i.val p.1 := (abs_pos.mpr hy).trans_eq (he.trans h)
        have hsq := Real.sq_sqrt (Real.sqrt_pos.mp hcap).le
        change (cap i.val p.1)^2 = 1-(p.1-3*((i.val:ℝ)+1))^2 at hsq
        rw [← he.trans h,sq_abs] at hsq
        unfold hole center
        linarith
  · rintro (⟨hy,hm⟩ | ⟨i,hi⟩)
    · refine ⟨hm,?_⟩
      have h := (holes_iff g p.1 p.2).1 hm.2
      rw [hy,abs_zero] at h ⊢
      exact le_antisymm (env_nonneg _ _) h
    · have hm : p ∈ domain g := (profile_nonneg_iff g p).mp ((seam_iff g p).mp (Or.inr ⟨i,hi⟩)).ge
      refine ⟨hm,le_antisymm ?_ ((holes_iff g p.1 p.2).1 hm.2)⟩
      rw [hole_eq_cap i hi]
      exact cap_le_env i _

private def clamp (h y : ℝ) := max (-h) (min y h)

private theorem clamp_pos {h y : ℝ} (h0 : 0 ≤ h) (hh : h ≤ y) : clamp h y = h :=
  by simp [clamp,min_eq_right hh,max_eq_right (by linarith : -h ≤ h)]
private theorem clamp_neg {h y : ℝ} (h0 : 0 ≤ h) (hh : y ≤ -h) : clamp h y = -h :=
  by simp [clamp,min_eq_left (show y ≤ h by linarith),max_eq_left hh]

private def slide (g : ℕ) (t : unitInterval) (p : Plane) : Plane :=
  (p.1,(1-t.val)*p.2+t.val*clamp (envelope g p.1) p.2)

private theorem slide_continuous (g : ℕ) : Continuous (fun q : unitInterval × Plane => slide g q.1 q.2) := by
  have hc := envelope_continuous g
  unfold slide clamp; fun_prop

private theorem slide_bounds (g : ℕ) (p : domain g) (t : unitInterval) :
    envelope g p.val.1 ≤ |(slide g t p.val).2| ∧ |(slide g t p.val).2| ≤ |p.val.2| := by
  let h := envelope g p.val.1
  have h0 : 0 ≤ h := env_nonneg .. 
  have hh : h ≤ |p.val.2| := (holes_iff g _ _).mp p.property.2
  change h ≤ |(1-t.val)*p.val.2+t.val*clamp h p.val.2| ∧ _ ≤ _
  by_cases hy : 0 ≤ p.val.2
  · rw [abs_of_nonneg hy] at hh
    have ht := mul_nonneg t.property.1 (sub_nonneg.mpr hh)
    have ht' := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hh)
    change h ≤ |(1-t.val)*p.val.2+t.val*clamp h p.val.2| ∧ |(1-t.val)*p.val.2+t.val*clamp h p.val.2| ≤ |p.val.2|
    rw [clamp_pos h0 hh,abs_of_nonneg hy,abs_of_nonneg (by nlinarith)]
    constructor <;> nlinarith
  · have hy' := (lt_of_not_ge hy).le
    rw [abs_of_nonpos hy'] at hh
    have ht := mul_nonneg t.property.1 (sub_nonneg.mpr hh)
    have ht' := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hh)
    change h ≤ |(1-t.val)*p.val.2+t.val*clamp h p.val.2| ∧ |(1-t.val)*p.val.2+t.val*clamp h p.val.2| ≤ |p.val.2|
    rw [clamp_neg h0 (by linarith),abs_of_nonpos hy',abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith

private theorem slide_domain (g : ℕ) (p : domain g) (t : unitInterval) : slide g t p.val ∈ domain g := by
  have hb := slide_bounds g p t
  refine ⟨?_,(holes_iff g _ _).2 hb.1⟩
  have hp := p.property.1
  change 0 ≤ (radius g)^2 - p.val.1^2 - p.val.2^2 at hp
  change 0 ≤ (radius g)^2 - p.val.1^2 - (slide g t p.val).2^2
  linarith [sq_le_sq.mpr hb.2]

private theorem clamp_abs {h y : ℝ} (hh : 0 ≤ h) (hy : h ≤ |y|) : |clamp h y| = h := by
  by_cases hs : 0 ≤ y
  · rw [abs_of_nonneg hs] at hy
    rw [clamp_pos hh hy,abs_of_nonneg hh]
  · rw [abs_of_neg (lt_of_not_ge hs)] at hy
    rw [clamp_neg hh (by linarith),abs_neg,abs_of_nonneg hh]

def retractSpine (g : ℕ) : C(domain g,spine g) where
  toFun p := ⟨slide g 1 p.val,slide_domain g p 1,by
    change |(1-(1:unitInterval).val)*p.val.2+(1:unitInterval).val*clamp _ _| = _
    simpa [slide] using clamp_abs (env_nonneg g p.val.1) ((holes_iff g _ _).mp p.property.2)⟩
  continuous_toFun := Continuous.subtype_mk ((slide_continuous g).comp (continuous_const.prodMk continuous_subtype_val)) _

def includeSpine (g : ℕ) : C(spine g,domain g) := ⟨fun q => ⟨q.val,q.property.1⟩,by fun_prop⟩

def slideHomotopy (g : ℕ) : (ContinuousMap.id (domain g)).Homotopy ((includeSpine g).comp (retractSpine g)) where
  toFun q := ⟨slide g q.1 q.2.val,slide_domain g q.2 q.1⟩
  continuous_toFun := Continuous.subtype_mk ((slide_continuous g).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))) _
  map_zero_left q := by apply Subtype.ext; simp [slide]
  map_one_left _ := rfl

theorem slide_fixes (g : ℕ) (t : unitInterval) (p : spine g) :
    slideHomotopy g (t,includeSpine g p) = includeSpine g p := by
  apply Subtype.ext
  have hh := p.property.2
  have hcl : clamp (envelope g p.val.1) p.val.2 = p.val.2 := by
    by_cases h : 0 ≤ p.val.2
    · rw [abs_of_nonneg h] at hh
      rw [clamp_pos (env_nonneg ..) hh.ge,hh]
    · rw [abs_of_neg (lt_of_not_ge h)] at hh
      rw [clamp_neg (env_nonneg ..) (by linarith),←hh,neg_neg]
  change (p.val.1, (1-t.val)*p.val.2+t.val*clamp (envelope g p.val.1) p.val.2) = p.val
  rw [hcl]
  congr 1
  ring

def planarSpineEquiv (g : ℕ) : ContinuousMap.HomotopyEquiv (domain g) (spine g) where
  toFun := retractSpine g
  invFun := includeSpine g
  left_inv := ⟨(slideHomotopy g).symm⟩
  right_inv := by
    have h : (retractSpine g).comp (includeSpine g) = ContinuousMap.id (spine g) := by
      apply ContinuousMap.ext
      intro p
      apply Subtype.ext
      exact congrArg (fun d : domain g => d.val) (slide_fixes g 1 p)
    rw [h]

end EmbeddedSurfaces.Geometry.Seed
