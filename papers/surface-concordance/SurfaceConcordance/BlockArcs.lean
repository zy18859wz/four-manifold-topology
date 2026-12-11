import SurfaceConcordance.BlockGeometry

/-! Two complementary embedded arcs of the actual unit additive circle.
Both run between the same endpoints, in opposite directions. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def alongArc (x a : ℝ) : C(I,Cycle) :=
  ⟨fun z => ang (x + a*z.val), ang.continuous.comp (by fun_prop)⟩

theorem along_inj (x a : ℝ) (h : -1 < a) (k : a < 1) (ne : a ≠ 0) :
    Function.Injective (alongArc x a) := by
  intro t u e
  obtain ⟨i,hi⟩ := Klein.congruent (x:=x+a*t.val) (y:=x+a*u.val) e
  have lo : -(1:ℝ) < a * (t.val-u.val) ∧ a * (t.val-u.val) < 1 := by
    have w : |a| < 1 := abs_lt.mpr ⟨h,k⟩
    have v : |t.val-u.val| ≤ 1 := abs_le.mpr (by constructor <;>
      linarith [t.property.1,t.property.2,u.property.1,u.property.2])
    exact abs_lt.mp (by rw [abs_mul]; nlinarith [abs_nonneg a])
  have z : -1 < i ∧ i < 1 := by
    exact_mod_cast (show (-1:ℝ) < i ∧ (i:ℝ) < 1 by constructor <;> linarith [lo.1,lo.2])
  rw [show i = 0 by omega,Int.cast_zero,zero_add] at hi
  exact Subtype.ext (mul_left_cancel₀ ne (add_left_cancel hi.symm))

theorem along_edge (x a : ℝ) {t : I} (ht : t = 0 ∨ t = 1) :
    alongArc x a t = alongArc x (a-1) t := by
  rcases ht with rfl|rfl
  · simp [alongArc]
  · change ang (x+a*1) = ang (x+(a-1)*1)
    have h := Klein.int_shift (x+(a-1)*1) 1
    rw [show (↑(1:ℤ):ℝ)+(x+(a-1)*1) = x+a*1 by push_cast; ring] at h
    exact h

theorem along_meet (x a : ℝ) (ha : 0 < a) (hb : a < 1) {t u : I}
    (e : alongArc x a t = alongArc x (a-1) u) :
    (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = 1) := by
  obtain ⟨i,hi⟩ := Klein.congruent (x:=x+a*t.val) (y:=x+(a-1)*u.val) e
  rcases le_or_gt i 0 with l|l
  · have h : (i:ℝ) ≤ 0 := by exact_mod_cast l
    have p : 0 ≤ a*t.val := mul_nonneg ha.le t.property.1
    have q : 0 ≤ (1-a)*u.val := mul_nonneg (by linarith) u.property.1
    exact .inl ⟨Subtype.ext ((mul_eq_zero.mp (show a*t.val = 0 by linarith)).resolve_left ha.ne'),
      Subtype.ext ((mul_eq_zero.mp (show (1-a)*u.val = 0 by linarith)).resolve_left (by linarith))⟩
  · have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have p : 0 ≤ a*(1-t.val) := mul_nonneg ha.le (sub_nonneg.mpr t.property.2)
    have q : 0 ≤ (1-a)*(1-u.val) := mul_nonneg (by linarith) (sub_nonneg.mpr u.property.2)
    exact .inr ⟨Subtype.ext (sub_eq_zero.mp
      ((mul_eq_zero.mp (show a*(1-t.val) = 0 by linarith)).resolve_left ha.ne')).symm,
      Subtype.ext (sub_eq_zero.mp
      ((mul_eq_zero.mp (show (1-a)*(1-u.val) = 0 by linarith)).resolve_left (by linarith))).symm⟩

theorem along_cover (x a : ℝ) (ha : 0 < a) (hb : a < 1) (p : Cycle) :
    p ∈ range (alongArc x a) ∨ p ∈ range (alongArc x (a-1)) := by
  let v := AddCircle.equivIco (1:ℝ) (x+(a-1)) p
  have e : ang v = p := AddCircle.coe_equivIco
  have l : x+(a-1) ≤ v.val := v.property.1
  have u : v.val < x+(a-1)+1 := v.property.2
  rcases le_total x v.val with h|h
  · refine .inl ⟨⟨(v.val-x)/a,div_nonneg (by linarith) ha.le,
      (div_le_iff₀ ha).mpr (by linarith)⟩,?_⟩
    change ang (x+a*((v.val-x)/a)) = p
    rwa [mul_div_cancel₀ _ ha.ne',add_sub_cancel]
  · have b : 0 < 1-a := by linarith
    refine .inr ⟨⟨(x-v.val)/(1-a),div_nonneg (by linarith) b.le,
      (div_le_iff₀ b).mpr (by linarith)⟩,?_⟩
    change ang (x+(a-1)*((x-v.val)/(1-a))) = p
    apply Eq.trans _ e
    exact congrArg ang (by field_simp; ring)

theorem along_range (x a : ℝ) (ha : 0 < a) :
    range (alongArc x a) = ang '' Icc x (x+a) := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨x+a*t.val,⟨by nlinarith [t.property.1],by nlinarith [t.property.2]⟩,rfl⟩
  · rintro ⟨t,⟨ht,kt⟩,rfl⟩
    refine ⟨⟨(t-x)/a,div_nonneg (by linarith) ha.le,(div_le_iff₀ ha).mpr (by linarith)⟩,?_⟩
    change ang (x+a*((t-x)/a)) = ang t
    rw [mul_div_cancel₀ _ ha.ne',add_sub_cancel]
end SurfaceConcordance.GraphBuild
