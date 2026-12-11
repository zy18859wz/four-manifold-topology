import SurfaceConcordance.FamilyParityCover
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Integer and mod-two signed counts on a parameter interval. The continuous
function is locally injective at its zeros, a topological simple-zero condition.
No theorem on degrees or characteristic classes is assumed. -/
noncomputable section
namespace SurfaceConcordance.HeightCrossings
open Filter Topology Set
open scoped Classical

def positive (x : ℝ) : ℤ := if 0 < x then 1 else 0

/-- The positive-side indicator of a single increasing or decreasing zero. -/
def step (x : I) (up : Bool) (t : I) : ℤ :=
  if up then (if x < t then 1 else 0) else (if t < x then 1 else 0)

def weight (up : Bool) : ℤ := if up then 1 else -1

variable (a : C(I,ℝ))

abbrev Roots := {t : I // a t = 0}

theorem simple_crossing (x : Roots a) (loc : ∃ U ∈ 𝓝 x.val, InjOn a U) :
    ∃ up : Bool, ∀ᶠ t in 𝓝 x.val, positive (a t) = step x.val up t := by
  obtain ⟨U,hu,inj⟩ := loc
  obtain ⟨l,r,hx,nh,sub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  rcases a.continuous.continuousOn.strictMonoOn_of_injOn_Icc' (hx.1.trans hx.2) (inj.mono sub) with h|h
  · refine ⟨true,?_⟩
    filter_upwards [nh] with t ht
    have e : 0 < a t ↔ x.val < t := by simpa only [x.property] using h.lt_iff_lt hx ht
    simp [positive,step,e]
  · refine ⟨false,?_⟩
    filter_upwards [nh] with t ht
    have e : 0 < a t ↔ t < x.val := by simpa only [x.property] using h.lt_iff_gt hx ht
    simp [positive,step,e]

theorem step_away {x t : I} (ne : x ≠ t) (up : Bool) :
    ∀ᶠ u in 𝓝 t, step x up u = step x up t := by
  rcases ne.lt_or_gt with h|h
  · filter_upwards [Ioi_mem_nhds h] with u hu
    have l : x < u := hu
    simp [step,l,h,not_lt.mpr h.le,not_lt.mpr l.le]
  · filter_upwards [Iio_mem_nhds h] with u hu
    have l : u < x := hu
    simp [step,l,h,not_lt.mpr h.le,not_lt.mpr l.le]

theorem positive_away {t : I} (ne : a t ≠ 0) :
    ∀ᶠ u in 𝓝 t, positive (a u) = positive (a t) := by
  rcases ne.lt_or_gt with h|h
  · filter_upwards [a.continuous.continuousAt.eventually (gt_mem_nhds h)] with u hu
    simp [positive,not_lt.mpr h.le,not_lt.mpr (show a u < 0 from hu).le]
  · filter_upwards [a.continuous.continuousAt.eventually (lt_mem_nhds h)] with u hu
    simp [positive,h,show 0 < a u from hu]

theorem sum_away (u : Roots a → Bool) (s : Finset (Roots a)) {t : I}
    (ne : ∀ x ∈ s, x.val ≠ t) :
    ∀ᶠ y in 𝓝 t, (∑ x ∈ s, step x.val (u x) y) = ∑ x ∈ s, step x.val (u x) t := by
  filter_upwards [(eventually_all_finset s).mpr (fun x hx => step_away (ne x hx) (u x))]
    with y hy using Finset.sum_congr rfl hy

theorem signed_count [Fintype (Roots a)] (h₀ : a 0 ≠ 0) (h₁ : a 1 ≠ 0)
    (u : Roots a → Bool) (localStep : ∀ x : Roots a,
      ∀ᶠ t in 𝓝 x.val, positive (a t) = step x.val (u x) t) :
    ∑ x, weight (u x) = positive (a 1) - positive (a 0) := by
  let c (t : I) := positive (a t) - ∑ x, step x.val (u x) t
  have lc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    by_cases hz : a t = 0
    · let x : Roots a := ⟨t,hz⟩
      let s := Finset.univ.erase x
      have ne : ∀ y ∈ s, y.val ≠ t := fun y hy e =>
        (Finset.mem_erase.mp hy).1 (Subtype.ext e)
      filter_upwards [sum_away a u s ne,localStep x] with w hw he
      have e (r : I) : (∑ y, step y.val (u y) r) =
          (∑ y ∈ s, step y.val (u y) r) + step x.val (u x) r :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ x)).symm
      change positive (a w) - _ = positive (a t) - _
      rw [e w,e t,hw,he,show positive (a t) = step x.val (u x) t from (localStep x).self_of_nhds]
      omega
    · have ne : ∀ y ∈ (Finset.univ : Finset (Roots a)), y.val ≠ t :=
        fun y _ e => hz (e ▸ y.property)
      filter_upwards [sum_away a u Finset.univ ne,positive_away a hz] with w hw he
      exact congrArg₂ (· - ·) he hw
  have e := lc.apply_eq_of_preconnectedSpace 1 0
  have w (x : Roots a) : weight (u x) = step x.val (u x) 1 - step x.val (u x) 0 := by
    have l : (0:I) < x.val := lt_of_le_of_ne bot_le (fun e => h₀ (e.symm ▸ x.property))
    have r : x.val < (1:I) := lt_of_le_of_ne le_top (fun e => h₁ (e ▸ x.property))
    cases h : u x <;> simp [weight,step,l,r,not_lt.mpr l.le,not_lt.mpr r.le]
  rw [Finset.sum_congr rfl (fun x _ => w x),Finset.sum_sub_distrib]
  dsimp [c] at e
  omega

theorem mod_two_count [Finite (Roots a)] (h₀ : a 0 ≠ 0) (h₁ : a 1 ≠ 0)
    (loc : ∀ x : Roots a, ∃ U ∈ 𝓝 x.val, InjOn a U) :
    (Nat.card (Roots a) : ZMod 2) = ((positive (a 1) - positive (a 0) : ℤ) : ZMod 2) := by
  letI := Fintype.ofFinite (Roots a)
  choose u hu using fun x => simple_crossing a x (loc x)
  have w (x : Roots a) : (weight (u x) : ZMod 2) = 1 := by
    cases e : u x <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true] <;> decide
  rw [← signed_count a h₀ h₁ u hu,Int.cast_sum,Nat.card_eq_fintype_card]
  simp [w]
end SurfaceConcordance.HeightCrossings
