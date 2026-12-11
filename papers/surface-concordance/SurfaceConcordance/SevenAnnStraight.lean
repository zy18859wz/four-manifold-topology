import SurfaceConcordance.SevenAnn

/-! The last sheet is the first one encountered along every vertical
segment of the thickened annulus. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

def straightBlock (hd : 0 < d) : C(Ann × Width,Q) :=
  ⟨fun z => (annular (crossW z.2,z.1.2),heightTo (times d (last hd)) z.1.1),
   (annular.continuous.comp ((crossW.continuous.comp continuous_snd).prodMk
     continuous_fst.snd)).prodMk
       (unitInterval.continuous_symm.comp (continuous_fst.fst.mul continuous_const))⟩

theorem straight_wide (hd : 0 < d) : WideAnn (straight hd) (sheets d) := by
  let k := times d (last hd)
  have hi : Function.Injective (heightTo k) := heightTo_inj (time_interior (last hd)).2
  refine ⟨straightBlock hd,(straightBlock hd).continuous.isClosedEmbedding ?_,?_,?_,?_,?_⟩
  · intro x y e
    obtain ⟨a,h⟩ := Prod.mk.inj e
    obtain ⟨w,u⟩ := Prod.mk.inj (annular_closed.injective a)
    exact Prod.ext (Prod.ext (hi h) u) (crossW_inj w)
  · intro z
    exact Prod.ext (congrArg (fun r => annular (r,z.2)) crossW_zero) rfl
  · intro u w
    exact Prod.ext rfl (heightTo_start k)
  · intro z w
    change heightTo k z.1 = 1 ↔ z.1 = 0
    rw [← heightTo_start k,hi.eq_iff]
  · intro z w
    have above : k ≤ heightTo k z.1 := by
      change (k:ℝ) ≤ (heightTo k z.1:ℝ)
      rw [heightTo_val]
      nlinarith [mul_nonneg (sub_nonneg.mpr z.1.property.2) (sub_nonneg.mpr k.property.2)]
    change includeQ (annular (crossW w,z.2),heightTo k z.1) ∈ sheets d ↔ _
    rw [upper_extension hd _ _ above]
    change heightTo k z.1 = k ↔ _
    exact ⟨fun e => hi (e.trans (heightTo_end k).symm),
      fun e => e.symm ▸ heightTo_end k⟩

end SurfaceConcordance.GraphBuild.Cyclic
