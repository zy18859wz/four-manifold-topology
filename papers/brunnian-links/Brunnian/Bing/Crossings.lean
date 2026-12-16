module

public import Brunnian.Bing.Dual
public import Brunnian.Bing.Rounding

/-!
# The alternating intersections with the core

The whole solid axis tube is fixed by the roundings. The normal
coordinate on the core is sin(t−θ). We find all its zeros in one
period, verify their signs by differentiation and isolate each in
a subinterval with endpoints off both balls.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

def start : ℝ := -(π/2)

theorem axis_in (t : ℝ) : axis t ∈ Round.h '' handle :=
  ⟨_,axis_handle t,axis_fixed t⟩

theorem axis_sphere (t : ℝ) : axis t ∈ sphere 4 := Round.h_emb.maps.image_subset (axis_in t)

theorem across_axis (θ t : ℝ) : across θ (axis t) = sin (t-θ) := by
  change cos θ*sin t - sin θ*cos t = _
  rw [sin_sub]; ring

theorem across_axis_derivative (θ t : ℝ) :
    HasDerivAt (fun u => across θ (axis u)) (cos (t-θ)) t := by
  simp_rw [across_axis]
  simpa using ((hasDerivAt_id' t).sub_const θ).sin

theorem roots {θ t : ℝ} (ht : t ∈ Icc start (start + period)) (hθ : 0 ≤ θ ∧ θ < π/2) :
    sin (t-θ) = 0 ↔ t = θ ∨ t = π + θ := by
  have lo : -π < t - θ := by unfold start at ht;linarith [ht.1,hθ.2]
  have hi : t - θ < π + π := by unfold start period at ht;linarith [ht.2,hθ.1,pi_pos]
  constructor
  · intro h
    rcases lt_trichotomy (t-θ) 0 with hn|hz|hp
    · exact False.elim ((sin_neg_of_neg_of_neg_pi_lt hn lo).ne h)
    · exact Or.inl (sub_eq_zero.mp hz)
    rcases lt_trichotomy (t-θ) π with hn|hz|hp'
    · exact False.elim ((sin_pos_of_pos_of_lt_pi hp hn).ne' h)
    · exact Or.inr (by linarith)
    have hq := sin_pos_of_pos_of_lt_pi (show 0 < t-θ-π by linarith) (by linarith)
    rw [sin_sub_pi,h,neg_zero] at hq
    exact False.elim (lt_irrefl _ hq)
  · rintro (rfl|rfl) <;> simp

namespace Rounding

variable {P : Parameters} {D : Disks} (R : Rounding P D)

theorem body_test (i : Fin 2) (t : ℝ) :
    axis t ∈ R.body i ↔ across (P.θ i) (axis t) = 0 := by
  refine ⟨fun hx => (R.body_sub i hx).2,fun h => ?_⟩
  have hy : axis t ∈ meridianSphere (P.θ i) := ⟨axis_sphere t,h⟩
  have hs : along (P.θ i) (axis t) ^2 = 1 := by rw [← u_of_flat hy];exact (axis_on t).2
  rw [R.body_unchanged _ (axis_in t),P.raw_eq]
  rcases sq_eq_one_iff.mp hs with e|e
  · exact Or.inl (Or.inr ⟨hy,by rw [e];linarith [P.r_lt]⟩)
  · exact Or.inr ⟨hy,by rw [e];linarith [P.r_lt]⟩

theorem hits (i : Fin 2) {t : ℝ} (ht : t ∈ Icc start (start + period)) :
    axis t ∈ R.body i ↔ t = P.θ i ∨ t = π + P.θ i := by
  rw [R.body_test,across_axis]
  exact roots ht (P.θ_bounds i)

theorem ordered :
    start < 0 ∧ 0 < P.α ∧ P.α < π ∧ π < π + P.α ∧ π + P.α < start + period := by
  unfold start period
  exact ⟨by linarith [pi_pos],P.α_pos,by linarith [P.α_lt,pi_pos],
    by linarith [P.α_pos],by linarith [P.α_lt]⟩

variable {X : Four} (γ : C(ℝ,X.pts))

theorem single (he : ∀ u, (γ u).val = axis u)
    {i : Fin 2} {a b t s : ℝ} (ht : t ∈ Ioo a b)
    (ha : start ≤ a) (hb : b ≤ start + period)
    (target : t = P.θ i ∨ t = π + P.θ i)
    (only : ∀ j, ∀ u ∈ Icc a b, (u = P.θ j ∨ u = π + P.θ j) → j = i ∧ u = t)
    (deriv : cos (t-P.θ i) = s) (nz : s ≠ 0) :
    SinglePass R.body (fun j => across (P.θ j)) γ i a b t s := by
  refine ⟨ht,?_,?_,nz⟩
  · intro j u hu
    rw [he,R.hits j ⟨ha.trans hu.1,hu.2.trans hb⟩]
    exact ⟨only j u hu,by rintro ⟨rfl,rfl⟩;exact target⟩
  · simp_rw [he,← deriv]
    exact across_axis_derivative _ _

theorem passages (he : ∀ u, (γ u).val = axis u) :
    SinglePass R.body (fun j => across (P.θ j)) γ 0 start (P.α/2) 0 1 ∧
    SinglePass R.body (fun j => across (P.θ j)) γ 1 (P.α/2) (π/2) P.α 1 ∧
    SinglePass R.body (fun j => across (P.θ j)) γ 0 (π/2) (π+P.α/2) π (-1) ∧
    SinglePass R.body (fun j => across (P.θ j)) γ 1 (π+P.α/2) (start+period) (π+P.α) (-1) := by
  have ha := P.α_pos
  have hb := P.α_lt
  have hp := pi_pos
  refine ⟨R.single γ he ?_ le_rfl ?_ (Or.inl rfl) ?_ (by simp) one_ne_zero,
    R.single γ he ?_ ?_ ?_ (Or.inl rfl) ?_ (by simp) one_ne_zero,
    R.single γ he ?_ ?_ ?_ (Or.inr (by simp)) ?_ (by simp) (by norm_num),
    R.single γ he ?_ ?_ le_rfl (Or.inr rfl) ?_ (by simp) (by norm_num)⟩
  all_goals try unfold start period
  all_goals try unfold start
  all_goals try constructor <;> linarith
  all_goals try linarith
  all_goals
    intro j u hu
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Parameters.θ₀,Parameters.θ₁,add_zero] <;>
      rintro (h|h) <;> solve | simp [h] | exfalso;linarith [hu.1,hu.2]

end Rounding
end Brunnian.Bing
