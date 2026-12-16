module

public import Brunnian.Bouquet.Axis
public import Brunnian.Bouquet.BarHomeo
public import Brunnian.Bouquet.Graph

/-!
# The compact retract is obtained by attaching exactly m intervals

The parameterizations on interiors are injective and disjoint.
Only the endpoints lie on the higher spheres. The two outer ends
meet the common point at infinity, including for a single interval.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Function Appendix
open scoped unitInterval OnePoint

variable {n m : ℕ} {i j : Fin m} {s t : I}

def vertices (n m : ℕ) : C(Cluster n m,↥(skeleton n m)) :=
  ⟨fun v => Set.inclusion (bars_subset n m) ((barHomeo n m).symm v),
    (continuous_inclusion (bars_subset n m)).comp (barHomeo n m).symm.continuous⟩

theorem vertices_inj (n m : ℕ) : Injective (vertices n m) :=
  (Set.inclusion_injective (bars_subset n m)).comp (barHomeo n m).symm.injective

def vertex {z : ↥(skeleton n m)} (hz : z.val ∈ bars n m) : Cluster n m :=
  barHomeo n m ⟨z.val,hz⟩

theorem vertex_eq {z : ↥(skeleton n m)} (hz : z.val ∈ bars n m) :
    vertices n m (vertex (z := z) hz) = z := by
  apply Subtype.ext
  exact congrArg (fun b : ↥(bars n m) => b.val) ((barHomeo n m).symm_apply_apply ⟨z.val,hz⟩)

theorem vertices_range (z : ↥(skeleton n m)) :
    z ∈ range (vertices n m) ↔ z.val ∈ bars n m := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ((barHomeo n m).symm v).property
  · intro h
    exact ⟨_,vertex_eq h⟩

theorem arc_unique (a : s ≠ 0) (b : s ≠ 1) (c : t ≠ 0) (d : t ≠ 1)
    (e : arc n i s = arc n j t) : i = j ∧ s = t := by
  have ef := congrArg Subtype.val e
  rw [arc_val,arc_val,axis_open _ _ a b,axis_open _ _ c d] at ef
  have eq : extend i (phase s) = extend j (phase t) :=
    congrArg Prod.fst (OnePoint.coe_injective ef)
  have hi := extend_interior (i := i) (phase_open a b)
  have hj := (extend_interior (i := j) (phase_open c d)).1
  rw [← eq] at hj
  have ij : i = j := by
    by_contra ne
    exact hi.2 (edge_wall (band_overlap hi.1 hj ne))
  subst j
  refine ⟨rfl,phase_injective ?_⟩
  have k := congrArg (ratio i) eq
  rwa [ratio_extend ((speed_le i _).trans_lt (phase_open a b)),
    ratio_extend ((speed_le i _).trans_lt (phase_open c d))] at k

theorem arc_cover (hm : 0 < m) (z : ↥(skeleton n m)) :
    z ∈ range (vertices n m) ∨ ∃ i t, arc n i t = z := by
  rw [vertices_range]
  rcases z with ⟨z,hz⟩
  induction z using OnePoint.rec with
  | infty => exact Or.inl (bars_infty _ _)
  | coe p =>
    rcases skeleton_some.mp hz with h|h
    · obtain ⟨i,hi⟩ := band_cover hm p.1
      obtain ⟨t,ht⟩ := phase_exists (ratio_mem hi)
      refine Or.inr ⟨i,t,Subtype.ext ?_⟩
      have v : speed i (phase t) < 1 := ht.symm ▸ ratio_speed i p.1
      rw [arc_val,axis_finite _ v,ht,extend_ratio]
      exact congrArg OnePoint.some (Prod.ext rfl h.symm)
    · exact Or.inl (bars_some.mpr h)

def axisGraph (n : ℕ) (hm : 0 < m) :
    Graph (Fin m) (Cluster n m) ↥(skeleton n m) where
  incl := vertices n m
  inj := vertices_inj n m
  arc := arc n
  src i := vertex (z := arc n i 0) (arc_zero n i)
  dst i := vertex (z := arc n i 1) (arc_one n i)
  lo i := (vertex_eq (z := arc n i 0) (arc_zero n i)).symm
  hi i := (vertex_eq (z := arc n i 1) (arc_one n i)).symm
  away i _ a b e := arc_away n i a b ((vertices_range _).mp e)
  unique _ _ _ _ := arc_unique
  cover := arc_cover hm

end Brunnian.Bouquet
