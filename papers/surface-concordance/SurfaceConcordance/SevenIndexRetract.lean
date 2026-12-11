import SurfaceConcordance.SevenIndexDisk
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}

namespace Double
variable (D : Double π)

theorem at_zero {x y : E} (e : π x = π y) : D.lift 0 x = D.lift 0 y := by
  apply (D.eq (x,pos 0) (y,pos 0)).mpr
  rcases (D.fibers x y).mp e with h|h
  · exact .inl (Prod.ext h rfl)
  · refine .inr (Prod.ext h ?_)
    apply Subtype.ext
    simp [turn,pos,reflect]

def zeroSection : C(B,D.Total) := by
  refine ⟨fun b => D.lift 0 (D.onto b).choose,?_⟩
  apply (D.covering.isOpenMap.isQuotientMap π.continuous D.onto).continuous_iff.mpr
  exact (D.lift 0).continuous.congr (fun x => D.at_zero (D.onto (π x)).choose_spec.symm)

theorem zero_over (x : E) : D.zeroSection (π x) = D.lift 0 x :=
  D.at_zero (D.onto _).choose_spec

theorem section_id : D.projection.comp D.zeroSection = ContinuousMap.id B :=
  ContinuousMap.ext fun b => (D.onto b).choose_spec

def shrink (r : I) (z : Disk) : Disk := ⟨(1-(r.val : ℂ)) * z.val,by
  have a : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  have b : ‖1 - (r.val : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr r.property.2)]
    exact sub_le_self _ r.property.1
  simpa only [Metric.mem_closedBall, dist_zero_right,norm_mul,one_mul] using
    mul_le_mul b a (norm_nonneg _) zero_le_one⟩

theorem shrink_reflect (r : I) (z : Disk) :
    shrink r (reflect z) = reflect (shrink r z) := by
  apply Subtype.ext
  simp [shrink,reflect]

def radial (r : I) (y : D.Total) : D.Total :=
  Quotient.lift (fun z : E × Disk => D.q (z.1,shrink r z.2)) (by
    intro x t h
    change t = x ∨ t = D.turn x at h
    rcases h with rfl | rfl
    · rfl
    · apply (D.eq _ _).mpr
      exact .inr (Prod.ext rfl (shrink_reflect _ _))) y

theorem radial_cont [T2Space E] : Continuous (fun p : I × D.Total => D.radial p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap D.quotient).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : I × (E × Disk) => D.q (p.2.1,shrink p.1 p.2.2))
  apply D.continuous_q.comp
  unfold shrink
  fun_prop

def contract [T2Space E] : (ContinuousMap.id D.Total).Homotopy (D.zeroSection.comp D.projection) where
  toFun p := D.radial p.1 p.2
  continuous_toFun := D.radial_cont
  map_zero_left := by
    intro y
    obtain ⟨⟨x,z⟩,rfl⟩ := D.surj y
    have e : shrink 0 z = z := Subtype.ext (by simp [shrink])
    exact congrArg (fun w => D.q (x,w)) e
  map_one_left := by
    intro y
    obtain ⟨⟨x,z⟩,rfl⟩ := D.surj y
    have e : shrink 1 z = pos 0 := Subtype.ext (by simp [shrink,pos])
    exact (congrArg (fun w => D.q (x,w)) e).trans (D.zero_over x).symm

theorem fixes_zero [T2Space E] (b : B) (t : I) :
    D.contract (t,D.zeroSection b) = D.zeroSection b := by
  obtain ⟨x,rfl⟩ := D.onto b
  rw [D.zero_over]
  exact congrArg (fun w => D.q (x,w)) (show shrink t (pos 0) = pos 0 from Subtype.ext (by simp [shrink,pos]))

theorem compact [CompactSpace E] : CompactSpace D.Total := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨D.surj.range_eq ▸ isCompact_range D.continuous_q⟩

end Double
end SurfaceConcordance.DiskBundle
