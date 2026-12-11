import SurfaceConcordance.SevenParam
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Geometric Set Topology
open Klein (Ann Mobius V reflect rim)
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band

theorem face_plus (u w : ℝ) :
    boxParam ((u,1),w) = boxOut ((1,ang u),clipW w) := by
  have h : toAnn (angular (u,1)) = (0,ang u) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [toAnn_val (x:=angular (u,1)) ⟨mem_univ _,by norm_num [angular],le_rfl⟩]
    norm_num [angular]
  change boxQ (toAnn (angular (u,1)),clipW w) = _
  rw [h,box_rim]

theorem face_minus (u w : ℝ) (hw : w ∈ thin) :
    boxParam ((u,-1),w) = boxOut ((1,ang (u+1/2)),clipW (-w)) := by
  rw [clipW_neg hw,← box_rim]
  refine (box_turn (feed ((u,-1),w))).symm.trans (congrArg boxQ ?_)
  refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) rfl
  · change 1 - ((toAnn (angular (u,-1))).1:ℝ) = _
    rw [toAnn_val (x:=angular (u,-1)) ⟨mem_univ _,le_rfl,by norm_num [angular]⟩]
    norm_num [angular]
  · change ang u + Band.half = ang (u+1/2)
    simp [ang,half,AddCircle.coe_add]

theorem sample_surj (p : Mobius) : ∃ y : Plane, angular y ∈ strip ∧ sample (angular y) = p := by
  obtain ⟨⟨t,u⟩,rfl⟩ := reflect.surj p
  obtain ⟨y,hy⟩ := angular_surj (u,1-2*t.val)
  have m : (u,1-2*t.val) ∈ strip :=
    ⟨mem_univ _,by dsimp; linarith [t.property.2],by dsimp; linarith [t.property.1]⟩
  refine ⟨y,hy.symm ▸ m,?_⟩
  rw [hy]
  refine congrArg reflect.q (Prod.ext (Subtype.ext ?_) rfl)
  rw [toAnn_val m]
  dsimp
  ring

theorem axis_subset : range axisBox ⊆ boxParam '' domain3 := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨y,hy,rfl⟩ := sample_surj p
  exact ⟨(y,0),⟨⟨hy,mem_univ _⟩,zero_thin⟩,boxParamAxis y⟩

end SurfaceConcordance.GraphBuild.Cyclic

