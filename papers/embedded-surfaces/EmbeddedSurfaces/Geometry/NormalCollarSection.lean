import EmbeddedSurfaces.Geometry.TubularExterior

/-! Comparing a one-sided parallel with an actual section of the unit circle
bundle in any product tubular neighborhood of a compact embedded surface. -/
noncomputable section
open Set Topology Function ContinuousMap
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.ProductTube
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
variable (D : ProductTube f)

/-- Evaluate a circle-valued section in the chosen product tube. -/
def unitSection (u : C(S,Circle)) : C(S,OpenComplement f) :=
  D.boundary.comp ((ContinuousMap.id S).prodMk u)

def collarSlice (c : C(S × unitInterval,X))
    (away : ∀ x t, 0 < (t:unitInterval).val → c (x,t) ∉ range f)
    (r : unitInterval) (hr : 0 < r.val) : C(S,OpenComplement f) :=
  ⟨fun x => ⟨c (x,r),away x r hr⟩,(c.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

private theorem small [CompactSpace S] (c : C(S × unitInterval,X)) (zero : ∀ x, c (x,0) = f x) :
    ∃ r : unitInterval, 0 < r.val ∧ ∀ x (t : unitInterval), t ≤ r → c (x,t) ∈ D.chart.target := by
  have h : (univ : Set S) ×ˢ ({0} : Set unitInterval) ⊆ c ⁻¹' D.chart.target := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t=0 := ht
    change c (x,0) ∈ D.chart.target
    rw [zero,← D.zero]
    exact D.chart.map_source (D.full ▸ mem_univ _)
  obtain ⟨U,V,_,ho,hu,hv,hs⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (D.chart.open_target.preimage c.continuous) h
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp ho 0 (hv (mem_singleton _))
  let r : unitInterval := ⟨min 1 (δ/2),⟨le_min zero_le_one (by positivity),min_le_left ..⟩⟩
  refine ⟨r,lt_min one_pos (by positivity),fun x t ht => hs ⟨hu (mem_univ x),ball ?_⟩⟩
  change |t.val - 0| < δ
  rw [sub_zero,abs_of_nonneg t.property.1]
  change t.val ≤ min 1 (δ/2) at ht
  exact (ht.trans (min_le_right 1 (δ/2))).trans_lt (half_lt_self hδ)

private theorem chart_away {x : S} {z : ℂ} (hz : z ≠ 0) : D.chart (x,z) ∉ range f := by
  rintro ⟨y,h⟩
  apply hz
  exact (congrArg Prod.snd (D.chart.injOn (D.full ▸ mem_univ (y,0)) (D.full ▸ mem_univ (x,z))
    ((D.zero y).trans h))).symm

private def angular {Y : Type} [TopologicalSpace Y] (z : C(Y,ℂ)) (hn : ∀ y, z y ≠ 0) : C(Y,Circle) :=
  ⟨fun y => ⟨‖z y‖⁻¹ • z y,by apply mem_sphere_zero_iff_norm.mpr; simp [norm_ne_zero_iff.mpr (hn y)]⟩,
    ((z.continuous.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (hn y))).smul z.continuous).subtype_mk _⟩

/-- Shrink one parallel uniformly inside the tube. Its nonzero normal
coordinate determines a circle-valued graph; straightening radius and
retracing the collar's base projection give a homotopy in the open complement. -/
theorem section_of_collar [CompactSpace S] (c : C(S × unitInterval,X))
    (zero : ∀ x, c (x,0) = f x)
    (away : ∀ x t, 0 < (t:unitInterval).val → c (x,t) ∉ range f) :
    ∃ u : C(S,Circle), Nonempty ((collarSlice c away 1 one_pos).Homotopy (D.unitSection u)) := by
  obtain ⟨r,hr,small⟩ := D.small c zero
  let time := Set.Icc.convexComb (1:unitInterval) r
  have time_pos (t : unitInterval) : 0 < (time t).val := by
    have e := Set.Icc.le_convexComb (x:=r) (y:=1) (show r ≤ 1 from r.property.2) (unitInterval.symm t)
    simpa [time,Set.Icc.convexComb_symm] using hr.trans_le e
  let shrink : (collarSlice c away 1 one_pos).Homotopy (collarSlice c away r hr) := {
    toFun w := ⟨c (w.2,time w.1),away _ _ (time_pos _)⟩
    continuous_toFun := (c.continuous.comp (continuous_snd.prodMk
      ((Set.Icc.continuous_convexComb _ _).comp continuous_fst))).subtype_mk _
    map_zero_left x := by apply Subtype.ext; simp [time,collarSlice]
    map_one_left x := by apply Subtype.ext; simp [time,collarSlice] }
  let h := Set.Icc.convexComb r (0:unitInterval)
  have bound (t : unitInterval) : h t ≤ r := by
    have e := Set.Icc.convexComb_le (x:=0) (y:=r) (show 0 ≤ r from r.property.1) (unitInterval.symm t)
    simpa [h,Set.Icc.convexComb_symm] using e
  let C₀ : C(unitInterval × S,S × ℂ) := ⟨fun w => D.chart.symm (c (w.2,h w.1)),
    D.chart.symm.continuousOn.comp_continuous
      (c.continuous.comp (continuous_snd.prodMk ((Set.Icc.continuous_convexComb _ _).comp continuous_fst)))
      (fun w => small w.2 _ (bound w.1))⟩
  have start (x : S) : C₀ (0,x) = D.chart.symm (c (x,r)) := by simp [C₀,h]
  have finish (x : S) : C₀ (1,x) = (x,0) := by
    simp only [C₀,h,ContinuousMap.coe_mk,Set.Icc.convexComb_one,zero,← D.zero]
    exact D.chart.left_inv (D.full ▸ mem_univ _)
  let z : C(S,ℂ) := ContinuousMap.snd.comp (C₀.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id S)))
  have nz (x : S) : z x ≠ 0 := by
    intro hz
    apply away x r hr
    refine ⟨(C₀ (0,x)).1,?_⟩
    rw [← D.zero,←hz]
    change D.chart (C₀ (0,x)) = c (x,r)
    rw [start,D.chart.right_inv (small _ _ le_rfl)]
  let u := angular z nz
  let k (w : unitInterval × S) := 1-w.1.val + w.1.val * ‖z w.2‖⁻¹
  have kpos (w : unitInterval × S) : 0 < k w := by
    dsimp only [k]
    by_cases ht : w.1.val = 1
    · simp [ht, norm_pos_iff.mpr (nz _)]
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne w.1.property.2 ht))
        (mul_nonneg w.1.property.1 (inv_nonneg.mpr (norm_nonneg _)))
  let straighten : (collarSlice c away r hr).Homotopy (D.unitSection u) := {
    toFun w := ⟨D.chart ((C₀ w).1,k w • z w.2),D.chart_away (smul_ne_zero (kpos w).ne' (nz w.2))⟩
    continuous_toFun := by
      have zk := z.continuous.comp (continuous_snd (X:=unitInterval))
      have tt := continuous_subtype_val.comp (continuous_fst (Y:=S) (X:=unitInterval))
      have ki : Continuous k := (continuous_const.sub tt).add (tt.mul (zk.norm.inv₀ fun w => norm_ne_zero_iff.mpr (nz w.2)))
      exact (D.continuous_chart.comp (C₀.continuous.fst.prodMk (ki.smul zk))).subtype_mk _
    map_zero_left x := by
      apply Subtype.ext
      change D.chart ((C₀ (0,x)).1,k (0,x) • (C₀ (0,x)).2) = _
      rw [show k (0,x) = 1 by simp [k],one_smul,Prod.mk.eta,start]
      exact D.chart.right_inv (small _ _ le_rfl)
    map_one_left x := by
      apply Subtype.ext
      change D.chart ((C₀ (1,x)).1,k (1,x) • z x) = D.chart (x,‖z x‖⁻¹ • z x)
      rw [finish,show k (1,x) = ‖z x‖⁻¹ by simp [k]] }
  exact ⟨u,⟨shrink.trans straighten⟩⟩

private def rotation (u : C(S,Circle)) : (S × ℂ) ≃ₜ (S × ℂ) where
  toFun x := (x.1,(u x.1:ℂ) * x.2)
  invFun x := (x.1,((u x.1:Circle)⁻¹ : Circle).val * x.2)
  left_inv x := by simp [← mul_assoc,(u x.1).coe_ne_zero]
  right_inv x := by simp [← mul_assoc,(u x.1).coe_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Rotate each *whole* normal disk by its circle section. The chart now
has the chosen unit section as its constant real parallel. -/
def reframe (u : C(S,Circle)) : ProductTube f where
  chart := (rotation u).toOpenPartialHomeomorph.trans D.chart
  full := by simp [OpenPartialHomeomorph.trans_source,D.full]
  zero x := by change D.chart (x,(u x:ℂ)*0) = _; rw [mul_zero,D.zero]

theorem reframe_section (u : C(S,Circle)) :
    (D.reframe u).unitSection (ContinuousMap.const _ 1) = D.unitSection u := by
  ext x
  change D.chart (x,(u x:ℂ) * (1:ℂ)) = D.chart (x,(u x:ℂ))
  rw [mul_one]

end EmbeddedSurfaces.Geometry.ProductTube

#print axioms EmbeddedSurfaces.Geometry.ProductTube.section_of_collar
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reframe_section
