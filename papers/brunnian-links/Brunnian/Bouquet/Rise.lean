module

public import Brunnian.Bouquet.Lift
public import Brunnian.Bouquet.Pieces

/-!
# Motion on the compactified strips

Infinity is fixed at every time. Uniform properness makes the motion
continuous there, even with the time varying. All the strip maps
agree pointwise on their intersections.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Filter
open scoped OnePoint

variable {n m : ℕ} {i j : Fin m} {z : OnePoint (Space n)} {p : Space n}

def rise (i : Fin m) (z : unitInterval × OnePoint (Space n)) : OnePoint (Space n) :=
  z.2.elim ∞ fun p => atFinite i (z.1,p)

@[simp] theorem rise_infty (i : Fin m) (t : unitInterval) :
    rise (n := n) i (t,∞) = ∞ := rfl

@[simp] theorem rise_some (i : Fin m) (t : unitInterval) (p : Space n) :
    rise i (t,↑p) = atFinite i (t,p) := rfl

theorem continuousAt_rise_infty (i : Fin m) (t : unitInterval) :
    ContinuousAt (rise (n := n) i) (t,∞) := by
  unfold ContinuousAt
  rw [rise_infty]
  apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
  rintro K ⟨_,hk⟩
  obtain ⟨R,h₀,hR⟩ := height_bound i hk
  have e := height_proper (n := n) i R
  have a : ∀ᶠ w : unitInterval × OnePoint (Space n) in 𝓝 (t,∞),
      w.2 ∈ OnePoint.some '' {q | height i q ≤ R}ᶜ ∪ {∞} :=
    continuousAt_snd.eventually (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨e.isClosed,e⟩)
  filter_upwards [a] with w hw
  rcases w with ⟨s,x⟩
  rcases hw with ⟨q,hq,hx⟩|hx
  · change (↑q : OnePoint (Space n)) = x at hx
    subst x
    have k : R < height i q := lt_of_not_ge hq
    exact atFinite_escape hR ((mul_le_of_le_one_right h₀ (factor_bound i s q)).trans_lt k)
  change x = ∞ at hx
  subst x
  exact Or.inr rfl

theorem continuousAt_rise (i : Fin m) (t : unitInterval) (h : z ∈ outside n m) :
    ContinuousAt (rise i) (t,z) := by
  induction z using OnePoint.rec with
  | infty => exact continuousAt_rise_infty i t
  | coe p =>
    have f : IsOpenEmbedding (fun w : unitInterval × Space n => (w.1,(↑w.2 : OnePoint (Space n)))) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (f.continuousAt_iff (x := (t,p)) (g := rise i)).mp (continuousAt_atFinite i t h)

@[simp] theorem rise_start (i : Fin m) (z : OnePoint (Space n)) : rise i (0,z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe p => simp [atFinite]

theorem rise_fixed (h : z ∈ strip n i) (b : z ∈ skeleton n m) (t : unitInterval) :
    rise i (t,z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe p => simp [atFinite,factor_fixed (strip_some.mp h) (skeleton_some.mp b) t]

theorem rise_agree (h : z ∈ strip n i) (k : z ∈ strip n j) (t : unitInterval) :
    rise i (t,z) = rise j (t,z) := by
  by_cases e : i = j
  · rw [e]
  have b := bars_subset n m (strip_overlap h k e)
  rw [rise_fixed h b,rise_fixed k b]

theorem rise_outside (h : z ∈ strip n i) (ho : z ∈ outside n m) (t : unitInterval) :
    rise i (t,z) ∈ outside n m := by
  induction z using OnePoint.rec with
  | infty => exact infinity_mem n m
  | coe p =>
    rw [rise_some]
    rcases (factor_nonneg i t p).eq_or_lt with e|s
    · rw [atFinite_zero e.symm]
      exact infinity_mem n m
    rw [atFinite_pos s]
    exact dilate_outside (strip_some.mp h) s ho

theorem rise_end (h : z ∈ strip n i) : rise i (1,z) ∈ skeleton n m := by
  induction z using OnePoint.rec with
  | infty => trivial
  | coe p =>
    rw [rise_some]
    rcases (factor_nonneg i 1 p).eq_or_lt with e|s
    · rw [atFinite_zero e.symm]
      trivial
    rw [atFinite_pos s]
    exact skeleton_some.mpr (dilate_end (strip_some.mp h) s)

end Brunnian.Bouquet
