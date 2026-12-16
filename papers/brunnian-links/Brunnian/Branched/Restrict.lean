module

public import Brunnian.Branched.Source
public import Brunnian.Links.Shrink

/-!
# Restricting a branch chart

A reduction in normal radius by a factor r downstairs is accompanied by
a reduction by a positive d-th root of r upstairs. This changes neither
the map nor any point of the branch sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

namespace Radial

theorem coord_shrink (t : ℝ) (x : V) :
    normalCoord (shrink t x) = (t : ℂ) * normalCoord x := by
  apply Complex.ext <;> simp [shrink,Round.scale,normalCoord]

theorem power_shrink (d : ℕ) (t : ℝ) (x : V) :
    normalPower d (shrink t x) = shrink (t^d) (normalPower d x) := by
  have h : normalCoord (normalPower d (shrink t x)) =
      normalCoord (shrink (t^d) (normalPower d x)) := by
    rw [Branched.coord_power,coord_shrink,coord_shrink,Branched.coord_power,mul_pow,
      Complex.ofReal_pow]
  funext j
  by_cases e : j = 0
  · subst j
    exact congrArg Complex.re h
  by_cases e₁ : j = 1
  · subst j
    exact congrArg Complex.im h
  have hj : 2 ≤ j.val := by omega
  rw [Branched.tail_power _ _ _ hj]
  simp [shrink,Round.scale,not_lt.mpr hj,Branched.tail_power d x j hj]

theorem same_belt (u : V → V) (t : ℝ) : (u ∘ shrink t) '' belt = u '' belt :=
  image_congr (fun _ hx => congrArg u (belt_fixed t hx))

theorem root {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ^ d = r := by
  have nd : d ≠ 0 := by omega
  have f : Continuous (fun t : ℝ => t ^ d) := by fun_prop
  have hm : r ∈ Icc ((0:ℝ)^d) (1^d) := by rw [zero_pow nd,one_pow]; exact ⟨hr.le,hr'⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one f.continuousOn hm
  have nz : 0 ≠ t := by
    intro eq
    subst t
    exact hr.ne ((zero_pow nd).symm.trans e)
  exact ⟨t,lt_of_le_of_ne ht.1 nz,ht.2,e⟩

end Radial

namespace BranchedSource
variable {N : Four} {u v w q : V → V} {d : ℕ}

theorem congr (a : BranchedSource N u v q d) (e : EqOn w u cap) :
    BranchedSource N w v q d := by
  have he : w '' belt = u '' belt := image_congr (e.mono belt_subset_cap)
  refine ⟨a.closed,a.order,a.base.congr e,a.lift,a.smooth,?_,by rw [he]; exact a.away⟩
  intro z hz
  have h := (Branched.power_cap (show d ≠ 0 from by have := a.order; omega)).mpr hz
  exact (a.formula z hz).trans (e h).symm

theorem shrink (a : BranchedSource N u v q d) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ w, BranchedSource N (u ∘ Radial.shrink r) w q d := by
  obtain ⟨t,ht,ht',e⟩ := Radial.root hr hr' a.order
  refine ⟨v ∘ Radial.shrink t,a.closed,a.order,a.base.comp (Radial.emb hr hr'),
    a.lift.comp (Radial.emb ht ht'),a.smooth,?_,?_⟩
  · intro z hz
    rw [comp_apply,a.formula _ (Radial.maps ⟨ht.le,ht'⟩ hz),Radial.power_shrink,e]
    rfl
  · rw [Radial.same_belt,Radial.same_belt]
    exact a.away

end BranchedSource
end Brunnian
