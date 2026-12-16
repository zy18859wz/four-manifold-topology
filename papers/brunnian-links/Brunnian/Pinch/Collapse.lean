module

public import Brunnian.Pinch.Strip

/-!
# Pinching parallel strips to a wedge of circles

Each coordinate is constantly 1 outside a compact cylinder. The open
strips supporting different coordinates are disjoint. The resulting
map on the compactified complement is continuous even at infinity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

variable {n m : ℕ}

def coord (i : Fin m) (z : OnePoint (Space n)) : Circle :=
  z.elim 1 fun p => strip (p.1 - center i) (1 - ‖p.2‖)

@[simp] theorem coord_infty (n : ℕ) (i : Fin m) :
    coord (n := n) i ∞ = 1 := rfl

@[simp] theorem coord_coe (i : Fin m) (p : Space n) :
    coord i (↑p : OnePoint (Space n)) = strip (p.1 - center i) (1 - ‖p.2‖) := rfl

theorem coord_near (i : Fin m) {p : Space n}
    (h : coord i (↑p : OnePoint (Space n)) ≠ 1) :
    |p.1 - center i| < 1 ∧ ‖p.2‖ ≤ 1 := by
  constructor
  · by_contra! k
    have hd : p.1 - center i ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one k)
    exact h (strip_out (by linarith [norm_nonneg p.2]) hd)
  · by_contra! k
    exact h (strip_strict (by linarith [abs_nonneg (p.1 - center i)]))

theorem coord_continuous_infty (n : ℕ) (i : Fin m) :
    ContinuousAt (coord (n := n) i) ∞ := by
  let K : Set (Space n) :=
    Icc (center i - 1) (center i + 1) ×ˢ Metric.closedBall (0 : E (n+1)) 1
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  apply OnePoint.continuousAt_infty.mpr
  intro s hs
  refine ⟨K,hc.isClosed,hc,fun p hp => ?_⟩
  change coord i (↑p : OnePoint (Space n)) ∈ s
  suffices h : coord i (↑p : OnePoint (Space n)) = 1 by
    rw [h]
    exact mem_of_mem_nhds hs
  by_contra h
  obtain ⟨h1,h2⟩ := coord_near i h
  obtain ⟨hl,hr⟩ := abs_lt.mp h1
  exact hp ⟨⟨by linarith,by linarith⟩,by simpa [Metric.mem_closedBall] using h2⟩

theorem coord_continuousOn (i : Fin m) :
    ContinuousOn (coord i) (outside n m) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  induction z using OnePoint.rec with
  | infty => exact coord_continuous_infty n i
  | coe p =>
    apply OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp
    have hc : Continuous (fun q : Space n => (q.1 - center i,1 - ‖q.2‖)) := by fun_prop
    have h : p.1 - center i = 0 → 1 - ‖p.2‖ ≠ 0 := by
      intro h1 h2
      exact (mem_outside.mp hz) i (sub_eq_zero.mp h1) (sub_eq_zero.mp h2).symm
    exact (strip_continuousAt h).comp
      (f := fun q : Space n => (q.1 - center i,1 - ‖q.2‖)) (hc.continuousAt (x := p))

theorem coord_disjoint (z : OnePoint (Space n)) {i j : Fin m}
    (hi : coord i z ≠ 1) (hj : coord j z ≠ 1) : i = j := by
  induction z using OnePoint.rec with
  | infty => exact (hi rfl).elim
  | coe p => exact center_unique (coord_near i hi).1 (coord_near j hj).1

theorem coord_support (z : OnePoint (Space n)) :
    (fun i : Fin m => coord i z) = (fun _ => 1) ∨
      () = () ∧ ∃ i : Fin m, ∀ j, j ≠ i → coord j z = 1 := by
  by_cases h : ∀ i : Fin m, coord i z = 1
  · exact Or.inl (funext h)
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Or.inr ⟨rfl,i,fun j hj => by_contra fun k => hj (coord_disjoint z k hi)⟩

def collapse (n m : ℕ) : C(↥(outside n m),Wedge () (Fin m)) where
  toFun z := ⟨((),fun i => coord i z.val),coord_support z.val⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    exact (continuousOn_iff_continuous_domRestrict.mp (coord_continuousOn i))

theorem collapse_base {z : ↥(outside n m)} (h : ∀ i : Fin m, coord i z.val = 1) :
    collapse n m z = Wedge.base () (Fin m) () :=
  Subtype.ext (Prod.ext rfl (funext h))

theorem collapse_outer {p : Space n} (hz : (↑p : OnePoint (Space n)) ∈ outside n m)
    (h : 1 ≤ ‖p.2‖) :
    collapse n m ⟨↑p,hz⟩ = Wedge.base () (Fin m) () := by
  apply collapse_base
  intro i
  by_cases hd : p.1 - center i = 0
  · have hne := mem_outside.mp hz i (sub_eq_zero.mp hd)
    exact strip_strict (by linarith [abs_nonneg (p.1 - center i),lt_of_le_of_ne h hne.symm])
  exact strip_out (by linarith [abs_nonneg (p.1 - center i)]) hd

theorem collapse_near {p : Space n} (hz : (↑p : OnePoint (Space n)) ∈ outside n m)
    (i : Fin m) (hi : |p.1 - center i| < 1) :
    collapse n m ⟨↑p,hz⟩ = Wedge.loop () i (strip (p.1 - center i) (1 - ‖p.2‖)) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  funext j
  by_cases h : j = i
  · subst j
    exact (Wedge.loop_self () i _).symm
  rw [Wedge.loop_other () h]
  change coord j (↑p : OnePoint (Space n)) = 1
  by_contra k
  exact h (center_unique (coord_near j k).1 hi)

end Brunnian.Pinch
