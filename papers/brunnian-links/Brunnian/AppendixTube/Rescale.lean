module

public import Brunnian.AppendixTube.Rejoin

/-!
# Rescaling the system of smooth tubes

A common positive factor in the normal plane preserves the smooth
embedding property. The reduced tubes, exterior, face sections and
radial cylinders agree exactly with those for the rescaled system.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix Manifold unitInterval
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m} {r : ℝ}

def scale (r : ℝ) (p : S n × ℂ) : S n × ℂ := (p.1,r • p.2)

theorem scale_smooth (r : ℝ) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (scale (n := n) r) :=
  contMDiff_fst.prodMk ((contDiff_id.const_smul r).contMDiff.comp contMDiff_snd)

theorem scale_open (h : 0 < r) : IsOpenEmbedding (scale (n := n) r) :=
  IsOpenEmbedding.id.prodMap (Homeomorph.smulOfNeZero r h.ne').isOpenEmbedding

theorem unscale (h : 0 < r) (p : S n × ℂ) : scale r⁻¹ (scale r p) = p := by
  simp [scale,h.ne']

theorem rescale_point (h : 0 < r) (p : S n × ℂ) : scale r (scale r⁻¹ p) = p := by
  simp [scale,h.ne']

theorem scale_norm (h : 0 < r) (p : S n × ℂ) : ‖(scale r p).2‖ = r * ‖p.2‖ := by
  simp [scale,Real.norm_of_nonneg h.le]

namespace Tubes
variable (T : Tubes L)

def rescale (h : 0 < r) : Tubes L where
  map i := T.map i ∘ scale r
  op i := (T.op i).comp (scale_open h)
  core i u := by simp [scale,T.core]
  disjoint _ _ a := (T.disjoint a).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

theorem rescale_smooth (ht : T.Smooth) (h : 0 < r) : (T.rescale h).Smooth := by
  intro i
  refine product_embedding (g := scale r⁻¹ ∘ T.inverse i) ((T.rescale h).op i).isEmbedding
    ((ht i).contMDiff.comp (scale_smooth (n := n) r)) ?_ ?_
  · exact fun p => (scale_smooth (n := n) r⁻¹).contMDiffAt.comp _ (T.inverse_smooth ht i (scale r p))
  intro p
  change scale r⁻¹ (T.inverse i (T.map i (scale r p))) = _
  rw [T.inverse_left,unscale h]

theorem rescale_tube (h : 0 < r) (i : Fin m) :
    (T.rescale h).tube i = T.smallOpen i r := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨scale r p,⟨mem_univ _,mem_ball_zero_iff.mpr ?_⟩,rfl⟩
    rw [scale_norm h]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hp.2) h).trans_eq (mul_one r)
  rintro ⟨p,hp,rfl⟩
  refine ⟨scale r⁻¹ p,⟨mem_univ _,mem_ball_zero_iff.mpr ?_⟩,
    congrArg (T.map i) (rescale_point h p)⟩
  rw [scale_norm (inv_pos.mpr h),inv_mul_lt_iff₀ h,mul_one]
  exact mem_ball_zero_iff.mp hp.2

theorem rescale_solid (h : 0 < r) (i : Fin m) :
    (T.rescale h).solid i = T.smallTube i r := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨scale r p,⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    rw [scale_norm h]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.2) h.le).trans_eq (mul_one r)
  rintro ⟨p,hp,rfl⟩
  refine ⟨scale r⁻¹ p,⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,
    congrArg (T.map i) (rescale_point h p)⟩
  rw [scale_norm (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
  exact mem_closedBall_zero_iff.mp hp.2

theorem rescale_exterior (h : 0 < r) :
    (T.rescale h).exterior = T.smallExterior (fun _ => r) := by
  simp only [exterior,smallExterior,T.rescale_tube]

theorem rescale_face (h : 0 < r) (i : Fin m) :
    range (fun u => ((T.rescale h).face i (u,minus)).val) = T.edge i r := rfl

theorem rescale_ray (h : 0 < r) (l : r ≤ 1) (i : Fin m) :
    (T.rescale h).ray i minus = T.initialRay i r := by
  ext y
  constructor
  · rintro ⟨⟨u,t⟩,rfl⟩
    have k : r * t.val ≤ r := (mul_le_mul_of_nonneg_left t.property.2 h.le).trans_eq (mul_one r)
    let s : I := ⟨r * t.val,mul_nonneg h.le t.property.1,k.trans l⟩
    refine ⟨(u,s),k,?_⟩
    exact congrArg (fun w => T.map i (u,w)) (smul_smul r t.val minus.val).symm
  rintro ⟨⟨u,t⟩,a,rfl⟩
  let s : I := ⟨t.val / r,div_nonneg t.property.1 h.le,(div_le_one h).mpr a⟩
  refine ⟨(u,s),?_⟩
  change T.map i (u,r • ((t.val/r) • minus.val)) = _
  rw [smul_smul,mul_div_cancel₀ _ h.ne']
  rfl

end Tubes
end Brunnian.AppendixTube
