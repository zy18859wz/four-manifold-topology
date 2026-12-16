module

public import Brunnian.Bicollar.Strip

/-!
# The two signs of the transverse coordinate

The zero set is precisely the middle plane. The two components of the
remaining strip have constant signs, and a nonzero derivative at the
center forces both signs to occur. No choice of normal orientation is
needed when flattening the disk.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bicollar

open Set Function Filter Topology

theorem line {c t : ℝ} (h : t ∈ Ioo (-c) c) : t • vertical ∈ slab c := by
  refine ⟨plane_smul (n := 4) ?_ _,(rho_lt _).mpr ?_,?_⟩
  · intro i hi
    simp [vertical,show i ≠ 3 by omega]
  · norm_num [KnotUnits.Stereo.sq3,vertical]
  · simpa [vertical] using h

theorem halves {c : ℝ} (h : 0 < c) :
    IsPathConnected (slab c ∩ {x : V | 0 < x 3}) ∧
    IsPathConnected (slab c ∩ {x : V | x 3 < 0}) := by
  let q : V →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  refine ⟨((slab_convex c).inter (convex_halfSpace_gt q.toLinearMap.isLinear 0)).isPathConnected
    ⟨(c/2) • vertical,line ⟨by linarith,by linarith⟩,?_⟩,
    ((slab_convex c).inter (convex_halfSpace_lt q.toLinearMap.isLinear 0)).isPathConnected
    ⟨(-c/2) • vertical,line ⟨by linarith,by linarith⟩,?_⟩⟩
  · change 0 < ((c/2) • vertical) 3
    simp [vertical,h]
  · change ((-c/2) • vertical) 3 < 0
    simp [vertical]
    linarith

theorem two_parts {A B U W T : Region} (ha : IsPathConnected A) (hb : IsPathConnected B)
    (hu : IsOpen U) (hw : IsOpen W) (hd : Disjoint U W)
    (e : A ∪ B = (T ∩ U) ∪ (T ∩ W)) (nu : (T ∩ U).Nonempty) (nw : (T ∩ W).Nonempty) :
    IsPathConnected (T ∩ U) ∧ IsPathConnected (T ∩ W) := by
  have ac : A ∪ B ⊆ U ∪ W := e.le.trans (union_subset_union inter_subset_right inter_subset_right)
  have a := ha.isConnected.isPreconnected.subset_or_subset hu hw hd (subset_union_left.trans ac)
  have b := hb.isConnected.isPreconnected.subset_or_subset hu hw hd (subset_union_right.trans ac)
  have aux {P Q : Region} (ep : P ∪ Q = (T ∩ U) ∪ (T ∩ W))
      (u : P ⊆ U) (w : Q ⊆ W) : T ∩ U = P ∧ T ∩ W = Q := by
    have m := ep.le.trans (union_subset inter_subset_left inter_subset_left)
    exact ⟨Subset.antisymm (fun _ hx => (ep.ge (Or.inl hx)).resolve_right
      fun h => disjoint_left.mp hd hx.2 (w h)) (subset_inter (subset_union_left.trans m) u),
      Subset.antisymm (fun _ hx => (ep.ge (Or.inr hx)).resolve_left
        fun h => disjoint_left.mp hd (u h) hx.2) (subset_inter (subset_union_right.trans m) w)⟩
  rcases a with u|v <;> rcases b with r|s
  · obtain ⟨x,hx⟩ := nw
    exact (disjoint_left.mp hd (union_subset u r (e.ge (Or.inr hx))) hx.2).elim
  · obtain ⟨e₁,e₂⟩ := aux e u s
    rw [e₁,e₂]
    exact ⟨ha,hb⟩
  · obtain ⟨e₁,e₂⟩ := aux ((union_comm _ _).trans e) r v
    rw [e₁,e₂]
    exact ⟨hb,ha⟩
  · obtain ⟨x,hx⟩ := nu
    exact (disjoint_left.mp hd hx.2 (union_subset v s (e.ge (Or.inl hx)))).elim

namespace Chart.Strip
variable {b : V → V} {F : V → ℝ} {O : Region} {w : Chart b} {c : ℝ}
    (p : Strip w F O c)
include p

theorem signs :
    (w.f '' slab c ∩ {x | 0 < F x}).Nonempty ∧
    (w.f '' slab c ∩ {x | F x < 0}).Nonempty := by
  let g : ℝ → ℝ := fun u => (F ∘ w.coord) (0+u • vertical)
  have d : deriv g 0 ≠ 0 := by
    rw [show deriv g 0 = _ from (p.regular_line (x := 0) 0).deriv]
    simp only [zero_smul,add_zero]
    exact w.normal p.co (by exact ⟨fun i _ => rfl,by simp [squareSum]⟩)
  have m : ∀ᶠ u in 𝓝 (0:ℝ), u ∈ Ioo (-c) c := isOpen_Ioo.mem_nhds
    ⟨neg_lt_zero.mpr p.pos,p.pos⟩
  have e {t} (h : t ∈ Ioo (-c) c) : g t = F (w.f (t • vertical)) := by
    simp only [g,zero_add,comp_apply,w.coord_eq (line h).1]
  have z : g 0 = 0 := by
    simp only [g,zero_smul,add_zero]
    exact w.zero p.co (by exact ⟨fun i _ => rfl,by simp [squareSum]⟩)
  constructor
  · by_contra hn
    apply d
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [m] with t ht
    rw [z,e ht]
    exact le_of_not_gt fun h => hn ⟨_,mem_image_of_mem _ (line ht),h⟩
  · by_contra hn
    apply d
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [m] with t ht
    rw [z,e ht]
    exact le_of_not_gt fun h => hn ⟨_,mem_image_of_mem _ (line ht),h⟩

theorem connected :
    IsPathConnected (w.f '' slab c ∩ {x | 0 < F x}) ∧
    IsPathConnected (w.f '' slab c ∩ {x | F x < 0}) := by
  have h := halves p.pos
  have o := p.co.smooth.continuous
  refine two_parts
    (h.1.image' (w.diff.smooth.continuousOn.mono (fun _ hx => hx.1.1)))
    (h.2.image' (w.diff.smooth.continuousOn.mono (fun _ hx => hx.1.1)))
    (isOpen_lt continuous_const o) (isOpen_lt o continuous_const)
    (disjoint_left.mpr (fun x hx hy => lt_asymm (show 0 < F x from hx) (show F x < 0 from hy))) ?_ p.signs.1 p.signs.2
  rw [← image_union,← inter_union_distrib_left,← inter_union_distrib_left]
  have nz {x : ℝ} (h : 0 < x ∨ x < 0) : x ≠ 0 := h.elim ne_of_gt ne_of_lt
  ext y
  constructor
  · rintro ⟨x,⟨hx,m⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx,lt_or_gt_of_ne (mt (p.level hx).mp
      (nz m)) |>.symm⟩
  · rintro ⟨⟨x,hx,rfl⟩,m⟩
    exact ⟨x,⟨hx,(lt_or_gt_of_ne (mt (p.level hx).mpr (nz m))).symm⟩,rfl⟩

end Chart.Strip
end Brunnian.Bicollar
