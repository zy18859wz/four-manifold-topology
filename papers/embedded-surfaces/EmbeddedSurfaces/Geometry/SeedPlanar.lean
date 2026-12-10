import EmbeddedSurfaces.Geometry.Statements
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A compact double in affine three-space of a round planar disk with g
pairwise disjoint round holes. The real level equation supplies both sheets
and the solid they enclose. -/
noncomputable section
open Set Function Topology Manifold
open scoped BigOperators ContDiff
namespace EmbeddedSurfaces.Geometry.Seed

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ
def xy (p : Space) : Plane := (p.1,p.2.1)
def point (p : Plane) (z : ℝ) : Space := (p.1,p.2,z)

def center {g : ℕ} (i : Fin g) : ℝ := 3*((i.val:ℝ)+1)
def radius (g : ℕ) : ℝ := 3*((g:ℝ)+1)
def outer (g : ℕ) (p : Plane) : ℝ := (radius g)^2 - p.1^2 - p.2^2
def hole {g : ℕ} (i : Fin g) (p : Plane) : ℝ := (p.1-center i)^2 + p.2^2-1
def profile (g : ℕ) (p : Plane) : ℝ := outer g p * ∏ i : Fin g, hole i p

/-- The closed disk after removing the g open unit disks. -/
def domain (g : ℕ) : Set Plane := {p | 0 ≤ outer g p ∧ ∀ i : Fin g, 0 ≤ hole i p}
def level (g : ℕ) (p : Space) := p.2.2^2 - profile g (xy p)
def surface (g : ℕ) : Set Space := {p | level g p = 0}
def body (g : ℕ) : Set Space := {p | level g p ≤ 0}

theorem radius_pos (g : ℕ) : 0 < radius g := by unfold radius; positivity

theorem center_pos {g : ℕ} (i : Fin g) : 0 < center i := by unfold center; positivity

theorem center_margin {g : ℕ} (i : Fin g) : center i + 3 ≤ radius g := by
  have h : (i.val : ℝ) + 1 ≤ (g:ℝ) := by exact_mod_cast i.isLt
  unfold radius center
  linarith

private theorem ordered_centers {g : ℕ} {i j : Fin g} (h : i < j) : center i + 3 ≤ center j := by
  have h' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
  unfold center; linarith

theorem hole_separation {g : ℕ} {i j : Fin g} (hne : i ≠ j) {p : Plane} (h : hole i p ≤ 0) :
    0 < hole j p := by
  unfold hole at h ⊢
  have hl : -1 ≤ p.1-center i := by nlinarith [sq_nonneg p.2,sq_nonneg (p.1-center i+1)]
  have hr : p.1-center i ≤ 1 := by nlinarith [sq_nonneg p.2,sq_nonneg (p.1-center i-1)]
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := ordered_centers h
    nlinarith [sq_nonneg (p.1-center j+1),sq_nonneg p.2]
  · have hh := ordered_centers h
    nlinarith [sq_nonneg (p.1-center j-1),sq_nonneg p.2]

theorem hole_inside {g : ℕ} {i : Fin g} {p : Plane} (h : hole i p ≤ 0) : 0 < outer g p := by
  unfold hole at h
  have hr : p.1-center i ≤ 1 := by nlinarith [sq_nonneg p.2,sq_nonneg (p.1-center i-1)]
  have hh := mul_le_mul_of_nonneg_right hr (center_pos i).le
  have hm : (center i+1)^2 < (radius g)^2 := by
    apply sq_lt_sq'; linarith [center_pos i,radius_pos g]; linarith [center_margin i]
  unfold outer
  nlinarith

theorem profile_nonneg_iff (g : ℕ) (p : Plane) : 0 ≤ profile g p ↔ p ∈ domain g := by
  constructor
  · intro hp
    have hh (i : Fin g) : 0 ≤ hole i p := by
      by_contra! hi
      have ha := hole_inside hi.le
      have hprod : 0 < ∏ j ∈ Finset.univ.erase i, hole j p := by
        apply Finset.prod_pos
        intro j hj
        exact hole_separation (Finset.ne_of_mem_erase hj).symm hi.le
      rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hp
      exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg ha (mul_neg_of_neg_of_pos hi hprod))
    refine ⟨?_,hh⟩
    by_contra! hn
    have hi (i : Fin g) : 0 < hole i p := by
      by_contra! hn'
      exact (not_lt_of_ge hn.le) (hole_inside hn')
    exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hn (Finset.prod_pos fun i _ => hi i))
  · intro hp
    exact mul_nonneg hp.1 (Finset.prod_nonneg fun i _ => hp.2 i)

theorem profile_pos_iff (g : ℕ) (p : Plane) :
    0 < profile g p ↔ 0 < outer g p ∧ ∀ i : Fin g, 0 < hole i p := by
  constructor
  · intro hp
    obtain ⟨ho,hi⟩ := (profile_nonneg_iff g p).mp hp.le
    refine ⟨ho.lt_of_ne (by intro he; simp [profile,← he] at hp),fun i => ?_⟩
    apply (hi i).lt_of_ne
    intro he
    rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← he] at hp
    simp at hp
  · rintro ⟨ho,hi⟩
    exact mul_pos ho (Finset.prod_pos fun i _ => hi i)

theorem profile_smooth (g : ℕ) : ContDiff ℝ ∞ (profile g) := by
  unfold profile outer hole
  fun_prop

theorem level_smooth (g : ℕ) : ContDiff ℝ ∞ (level g) := by
  have h := profile_smooth g
  unfold level xy
  fun_prop

theorem domain_compact (g : ℕ) : IsCompact (domain g) := by
  have hc : IsClosed (domain g) := by
    have he : domain g = (profile g) ⁻¹' Ici 0 := Set.ext (fun x => (profile_nonneg_iff g x).symm)
    rw [he]; exact isClosed_Ici.preimage (profile_smooth g).continuous
  apply IsCompact.of_isClosed_subset ((isCompact_Icc (α := ℝ) (a := -radius g) (b := radius g)).prod
    (isCompact_Icc (a := -radius g) (b := radius g))) hc
  intro p hp
  have h := hp.1
  change 0 ≤ (radius g)^2 - p.1^2 - p.2^2 at h
  have hg := radius_pos g
  exact ⟨(sq_le_sq.mp (by nlinarith [sq_nonneg p.2]) |> fun h : |p.1| ≤ |radius g| =>
      abs_le.mp (by simpa [abs_of_pos hg] using h)),
    (sq_le_sq.mp (by nlinarith [sq_nonneg p.1]) |> fun h : |p.2| ≤ |radius g| =>
      abs_le.mp (by simpa [abs_of_pos hg] using h))⟩

def upper (g : ℕ) (p : Plane) := point p (Real.sqrt (profile g p))
def lower (g : ℕ) (p : Plane) := point p (-Real.sqrt (profile g p))

theorem surface_sheets (g : ℕ) : surface g = upper g '' domain g ∪ lower g '' domain g := by
  ext q
  constructor
  · intro h
    have hh : q.2.2^2 = profile g (xy q) := sub_eq_zero.mp h
    have hmem := (profile_nonneg_iff g _).mp (hh ▸ sq_nonneg q.2.2)
    have he := Real.sqrt_sq_eq_abs q.2.2
    rcases le_total 0 q.2.2 with hq | hq
    · exact Or.inl ⟨xy q,hmem,by unfold upper; rw [← hh,he,abs_of_nonneg hq]; rfl⟩
    · exact Or.inr ⟨xy q,hmem,by unfold lower; rw [← hh,he,abs_of_nonpos hq,neg_neg]; rfl⟩
  · rintro (⟨p,h,rfl⟩|⟨p,h,rfl⟩)
    · exact sub_eq_zero.mpr (Real.sq_sqrt ((profile_nonneg_iff g _).mpr h))
    · exact sub_eq_zero.mpr (by simpa [lower,point,xy] using (Real.sq_sqrt ((profile_nonneg_iff g _).mpr h)))

theorem surface_compact (g : ℕ) : IsCompact (surface g) := by
  have hp := (profile_smooth g).continuous
  rw [surface_sheets]
  exact ((domain_compact g).image (show Continuous (upper g) by unfold upper point; fun_prop)).union
    ((domain_compact g).image (show Continuous (lower g) by unfold lower point; fun_prop))

end EmbeddedSurfaces.Geometry.Seed
