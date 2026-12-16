module

public import Brunnian.DiskProduct.Double
public import Mathlib.Order.Filter.Finite

/-!
# The first disk with small open disks removed

The centers can be prescribed arbitrarily. We allow different radii,
and prove that a common radius below any given positive bound exists.
The basepoint for the boundary computation may be any pair of points
on the two outer circles.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function FundamentalGroup Metric Filter Topology

variable {ι : Type}

structure Holes (ι : Type) where
  q : ι → ℂ
  r : ι → ℝ
  pos : ∀ i, 0 < r i
  small : ∀ i, ‖q i‖ + r i < 1
  apart : ∀ i j, i ≠ j → r i + r j < dist (q i) (q j)

namespace Holes

theorem choose [Finite ι] {q : ι → ℂ} (inj : Injective q) (inside : ∀ i, ‖q i‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Holes ι) (s : ℝ), H.q = q ∧ 0 < s ∧ s < ε ∧ ∀ i, H.r i = s := by
  have i : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, ‖q j‖ + s < 1 :=
    eventually_all.mpr fun j => (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr (inside j)))).mono fun s hs => by
        rw [add_comm]
        exact lt_sub_iff_add_lt.mp hs
  have d : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → s + s < dist (q a) (q b) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ n => (n h).elim
    have hd := dist_pos.mpr (inj.ne h)
    refine (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos hd))).mono fun s hs _ => ?_
    change s < dist (q a) (q b)/2 at hs
    linarith
  have e : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < ε :=
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε))
  obtain ⟨s,⟨p,u⟩,a,b⟩ := (e.and (i.and d)).exists
  exact ⟨⟨q,fun _ => s,fun _ => p,a,b⟩,s,rfl,p,u,fun _ => rfl⟩

variable (H : Holes ι)

def R : Set ℂ := closedBall 0 1 \ ⋃ i, ball (H.q i) (H.r i)
def outer : Set H.R := {x | ‖x.val‖ = 1}

theorem mem_R {x : ℂ} : x ∈ H.R ↔ ‖x‖ ≤ 1 ∧ ∀ i, H.r i ≤ dist x (H.q i) := by
  simp [R,Metric.mem_ball]

theorem compact : IsCompact H.R :=
  (isCompact_closedBall (0 : ℂ) 1).diff (isOpen_iUnion fun _ => isOpen_ball)

theorem small_ball (i : ι) {x : ℂ} (hx : x ∈ closedBall (H.q i) (H.r i)) : ‖x‖ < 1 := by
  have l : dist x 0 ≤ dist x (H.q i) + dist (H.q i) 0 := dist_triangle _ _ _
  rw [dist_zero_right,dist_zero_right] at l
  exact lt_of_le_of_lt (l.trans ((add_le_add_left (mem_closedBall.mp hx) _).trans_eq
    (add_comm _ _))) (H.small i)

theorem disjoint : Pairwise (fun i j =>
    Disjoint (closedBall (H.q i) (H.r i)) (closedBall (H.q j) (H.r j))) := by
  intro i j n
  refine disjoint_left.mpr fun x hi hj => (H.apart i j n).not_ge ?_
  exact (dist_triangle _ x _).trans
    (add_le_add ((dist_comm _ _).le.trans (mem_closedBall.mp hi)) (mem_closedBall.mp hj))

theorem circle_sub {x : ℂ} (h : ‖x‖ = 1) : x ∈ H.R := by
  refine H.mem_R.mpr ⟨h.le,fun i => ?_⟩
  by_contra! l
  exact h.not_lt (H.small_ball i (mem_closedBall.mpr l.le))

def point (c : Circle) : H.R := ⟨c.val,H.circle_sub (Circle.norm_coe c)⟩

theorem point_mem (c : Circle) : H.point c ∈ H.outer := Circle.norm_coe c

theorem groups (u v : Circle) :
    Surjective (map (first H.outer) (H.point u,v)) ∧
    (map (first H.outer) (H.point u,v)).ker = (map (fiber (H.point u)) v).range ∧
    Injective (map (fiber (H.point u)) v) ∧
    Bijective (map (boundary H.outer) (first H.outer (H.point u,v))) :=
  boundary_groups (H.point_mem u) v

end Holes
end Brunnian.DiskProduct
