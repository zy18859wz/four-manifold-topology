module

public import Brunnian.AppendixTube.SmoothFace

/-!
# A collar of every face inside the compact exterior

The parameter increases from radius 1 to radius 2. The resulting
embedding has an image containing an open neighbourhood of the face
in the exterior. For positive parameters the image is in the
ambient interior of the exterior.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Filter Topology Appendix unitInterval

theorem norm_project {w : ℂ} (h : w ≠ 0) : ‖w‖ • (project w).val = w := by
  change ‖w‖ • normalized w = _
  rw [normalized,ite_eq_right h,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem project_smul (c : Circle) {r : ℝ} (h : 0 < r) :
    project (r • c.val) = c := by
  have nz : r • c.val ≠ 0 := smul_ne_zero h.ne' (Circle.coe_ne_zero c)
  apply Subtype.ext
  change normalized (r • c.val) = _
  rw [normalized,ite_eq_right nz,norm_smul,Real.norm_of_nonneg h.le,Circle.norm_coe,mul_one,
    smul_smul,inv_mul_cancel₀ h.ne',one_smul]

variable {n m : ℕ}

def pushOut (p : (S n × Circle) × I) : S n × ℂ :=
  (p.1.1,(1+p.2.val) • p.1.2.val)

theorem pushOut_pos (t : I) : 0 < 1 + t.val := add_pos_of_pos_of_nonneg one_pos t.property.1

theorem pushOut_norm (p : (S n × Circle) × I) : ‖(pushOut p).2‖ = 1 + p.2.val := by
  change ‖(1 + p.2.val) • p.1.2.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg (pushOut_pos p.2).le,Circle.norm_coe,mul_one]

theorem pushOut_injective : Injective (pushOut (n := n)) := by
  intro p q h
  have k := congrArg (fun a : S n × ℂ => ‖a.2‖) h
  change ‖(pushOut p).2‖ = ‖(pushOut q).2‖ at k
  rw [pushOut_norm,pushOut_norm] at k
  refine Prod.ext (Prod.ext (congrArg (fun a : S n × ℂ => a.1) h) ?_)
    (Subtype.ext (add_left_cancel k))
  exact (project_smul p.1.2 (pushOut_pos p.2)).symm.trans
    ((congrArg (fun a : S n × ℂ => project a.2) h).trans (project_smul q.1.2 (pushOut_pos q.2)))

namespace Tubes
variable {L : Link n m} (T : Tubes L)

def collar (i : Fin m) : C((S n × Circle) × I,T.X) :=
  ⟨fun p => ⟨T.map i (pushOut p),
    (T.in_exterior i _).mpr (by rw [pushOut_norm]; exact le_add_of_nonneg_right p.2.property.1)⟩,
    ((T.op i).continuous.comp (show Continuous (pushOut (n := n)) by
      unfold pushOut; fun_prop)).subtype_mk _⟩

@[simp] theorem collar_val (i : Fin m) (p : (S n × Circle) × I) :
    (T.collar i p).val = T.map i (pushOut p) := rfl

@[simp] theorem collar_zero (i : Fin m) (x : S n × Circle) :
    T.collar i (x,0) = T.face i x := by
  apply Subtype.ext
  change T.map i (x.1,(1+(0:ℝ)) • x.2.val) = _
  rw [add_zero,one_smul]
  rfl

theorem collar_emb (i : Fin m) : IsClosedEmbedding (T.collar i) :=
  (T.collar i).continuous.isClosedEmbedding (fun _ _ h =>
    pushOut_injective ((T.op i).injective (congrArg (fun a : T.X => a.val) h)))

theorem collar_inside (i : Fin m) (x : S n × Circle) {t : I} (h : t ≠ 0) :
    (T.collar i (x,t)).val ∈ interior T.exterior := by
  rw [T.interior_exterior,T.collar_val]
  intro e
  obtain ⟨j,p,hp,b⟩ := mem_iUnion.mp e
  obtain ⟨rfl,rfl⟩ := T.joint b
  have u : ‖(pushOut (x,t)).2‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.2
  rw [pushOut_norm] at u
  have k : 1 + t.val ≤ 1 := u
  exact h (Subtype.ext (le_antisymm (show t.val ≤ 0 by linarith) t.property.1))

theorem collar_range (i : Fin m) :
    range (T.collar i) = Subtype.val ⁻¹'
      (T.map i '' (univ ×ˢ Metric.closedBall (0:ℂ) 2)) := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨pushOut p,⟨trivial,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    rw [pushOut_norm]
    linarith [p.2.property.2]
  · rintro ⟨⟨u,w⟩,hw,e⟩
    have l : 1 ≤ ‖w‖ := (T.in_exterior i (u,w)).mp (e.symm ▸ y.property)
    have r : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.mp hw.2
    let t : I := ⟨‖w‖-1,sub_nonneg.mpr l,by linarith⟩
    have a : 1 + t.val = ‖w‖ := add_sub_cancel _ _
    have k : pushOut ((u,project w),t) = (u,w) := by
      change (u,(1+t.val) • (project w).val) = _
      rw [a,norm_project (norm_pos_iff.mp (zero_lt_one.trans_le l))]
    exact ⟨((u,project w),t),Subtype.ext ((congrArg (T.map i) k).trans e)⟩

theorem collar_neighbourhood (i : Fin m) (x : S n × Circle) :
    range (T.collar i) ∈ 𝓝 (T.face i x) := by
  rw [T.collar_range]
  have o := (T.op i).isOpenMap _ (isOpen_univ.prod (Metric.isOpen_ball (x := (0:ℂ)) (ε := 2)))
  refine Filter.mem_of_superset ((o.preimage continuous_subtype_val).mem_nhds ?_) ?_
  · exact ⟨(x.1,x.2.val),⟨trivial,mem_ball_zero_iff.mpr (by
      change ‖x.2.val‖ < (2:ℝ)
      rw [Circle.norm_coe]; norm_num)⟩,rfl⟩
  exact preimage_mono (image_mono (prod_mono Subset.rfl Metric.ball_subset_closedBall))

end Tubes
end Brunnian.AppendixTube
