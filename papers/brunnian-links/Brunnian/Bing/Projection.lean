module

public import Brunnian.Bing.Rounding

/-!
# Local form of the projected clasp after smoothing

Near each crossing the first annulus still contains a full interval
in the product diameter, with strictly positive projected derivative.
The second sheet contains a neighborhood in the parallel sphere with
constant projection height and fixed real normal coordinate.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real Filter Topology KnotUnits

private theorem continuous_k : Continuous Round.k := by
  apply continuous_pi
  intro i
  simp only [Round.k,Round.scale]
  have h := Round.smooth_u.continuous
  split <;> fun_prop

namespace Rounding
variable {P : Parameters} {D : Disks} (R : Rounding P D)
    {s : ℝ} {p : V}

theorem near_guard (face : bd4 cap = seam) (i : Fin 2) {x : V}
    (hg : Round.k x ∈ P.guard D) :
    ∀ᶠ y in 𝓝 x, y ∈ P.pattern D i → y ∈ R.pattern i := by
  have h : Round.k x ∈ (closure (R.U i))ᶜ :=
    fun e => disjoint_left.mp (R.support.clasp i) e hg
  have hn := ((isClosed_closure.isOpen_compl).preimage continuous_k).mem_nhds
    (show x ∈ Round.k ⁻¹' (closure (R.U i))ᶜ from h)
  exact eventually_of_mem hn fun _ hy he =>
    (R.pattern_unchanged face i (inside_subset (P.pattern_inside D i face he)) hy).mpr he

theorem crossing_near (face : bd4 cap = seam) (hs : s^2 = 1) (hp : p ∈ sphere 1) :
    (∀ᶠ t in 𝓝 (s*cos P.α), ray 0 (P.a*t) (D.δ 0 p) ∈ R.pattern 0) ∧
    (∀ᶠ q in 𝓝[belt] (D.δ 0 p), ray P.α (s*P.a) q ∈ R.pattern 1) := by
  have sub : P.crossing D s ⊆ P.guard D := by
    rcases sq_eq_one_iff.mp hs with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  constructor
  · have h : Continuous (fun t : ℝ => ray 0 (P.a*t) (D.δ 0 p)) :=
      (smooth_ray 0).continuous.comp (by fun_prop :
        Continuous (fun t : ℝ => (P.a*t,D.δ 0 p)))
    have a := R.near_guard face 0 (x := P.tubePoint D s p) (sub (Or.inl ⟨p,hp,rfl⟩))
    have ht := h.continuousAt (x := s*cos P.α) |>.tendsto
    filter_upwards [ht.eventually a,isOpen_Ioo.mem_nhds (P.param_bound hs)] with t h₁ h₂
    exact h₁ (Or.inr ⟨t,Ioo_subset_Icc_self h₂,p,hp,rfl⟩)
  · have h : Continuous (ray P.α (s*P.a)) :=
      (smooth_ray P.α).continuous.comp (continuous_const.prodMk continuous_id)
    have a := R.near_guard face 1 (x := P.sheetPoint D s p) (sub (Or.inr ⟨p,hp,rfl⟩))
    have ht := h.continuousWithinAt (x := D.δ 0 p) (s := belt)
    have hc := ((compact_disk 2).image_of_continuousOn
      (D.chart 1).smooth.continuousOn).isClosed
    have hq : D.δ 0 p ∈ (D.δ 1 '' disk 2)ᶜ :=
      fun e => disjoint_left.mp (D.apart (by decide : (0:Fin 2) ≠ 1))
        ⟨p,sphere_disk_subset 1 hp,rfl⟩ e
    filter_upwards [ht.eventually a,mem_nhdsWithin_of_mem_nhds
      (hc.isOpen_compl.mem_nhds hq),self_mem_nhdsWithin] with q h₁ h₂ h₃
    apply h₁
    have raw : ray P.α (s*P.a) q ∈ P.punctured D 1 s :=
      ⟨q,⟨h₃,fun e => h₂ (image_mono (show openDisk ⊆ disk 2 from fun _ h => h.1) e)⟩,rfl⟩
    rcases sq_eq_one_iff.mp hs with rfl|rfl
    · exact Or.inl (Or.inl raw)
    · exact Or.inl (Or.inr raw)

theorem crossing_derivative (P : Parameters) (s : ℝ) (q : V) :
    HasDerivAt (fun t => ray 0 (P.a*t) q 0 - ray P.α (s*P.a) q 0)
      P.a (s*cos P.α) ∧ 0 < P.a := by
  change HasDerivAt (fun t => P.a*t*cos 0 - s*P.a*cos P.α) P.a (s*cos P.α) ∧ _
  rw [cos_zero]
  exact ⟨by simpa using (((hasDerivAt_id' (s*cos P.α)).const_mul P.a).sub_const
    (s*P.a*cos P.α)),P.a_pos⟩

end Rounding
end Brunnian.Bing
