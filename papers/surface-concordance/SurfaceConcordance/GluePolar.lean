import SurfaceConcordance.GlueOverlap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! Radial formulas for a punctured ball, the exterior collar and the two sides
of the real line. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Metric
abbrev Disk := ↥(closedBall (0 : Euc 4) 1)
abbrev Rim := ↥(sphere (0 : Euc 4) 1)
abbrev Ray := ↥(Ici (0 : ℝ))
abbrev Arm := Rim × Ray

def zeroRay : Ray := ⟨0,mem_Ici.mpr le_rfl⟩
def lip (x : Rim) : Arm := (x,zeroRay)
def center : Disk := ⟨0,by simp⟩
def rim (x : Rim) : Disk := ⟨x.val,sphere_subset_closedBall x.property⟩
theorem rim_cont : Continuous rim := continuous_subtype_val.subtype_mk _
theorem rim_norm (x : Rim) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

theorem rimConnected : ConnectedSpace Rim := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  norm_num [Euc]

theorem armConnected : ConnectedSpace Arm := by
  let _ := rimConnected
  let _ : ConnectedSpace Ray := isConnected_iff_connectedSpace.mp
    (isConnected_Ici)
  infer_instance

def polar (f : Ray → ℝ) (x : Arm) : Euc 4 := f x.2 • x.1.val

theorem polar_emb {f : Ray → ℝ} (pos : ∀ t, 0 < f t) (ef : IsEmbedding f) :
    IsEmbedding (polar f) := by
  let u := homeomorphUnitSphereProd (Euc 4)
  have h := ef.codRestrict (Ioi 0) pos
  exact IsEmbedding.subtypeVal.comp
    (u.symm.isEmbedding.comp (IsEmbedding.id.prodMap h))

theorem polar_norm {f : Ray → ℝ} (pos : ∀ t, 0 < f t) (x : Arm) :
    ‖polar f x‖ = f x.2 := by
  simp [polar,norm_smul,abs_of_pos (pos _)]

theorem polar_mem {f : Ray → ℝ} {v : Euc 4} (pos : ∀ t, 0 < f t) :
    v ∈ range (polar f) ↔ ‖v‖ ∈ range f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.2,(polar_norm pos x).symm⟩
  rintro ⟨t,h⟩
  have hp : 0 < ‖v‖ := h ▸ pos t
  let x : Rim := ⟨‖v‖⁻¹ • v,by simp [norm_smul,abs_of_pos hp,hp.ne']⟩
  refine ⟨(x,t),?_⟩
  change f t • ‖v‖⁻¹ • v = _
  rw [h,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

def growing (t : Ray) : ℝ := 1 + t.val
theorem growing_pos (t : Ray) : 0 < growing t := add_pos_of_pos_of_nonneg one_pos t.property

theorem growing_emb : IsEmbedding growing := by
  let g (s : ℝ) : Ray := ⟨max 0 (s-1),mem_Ici.mpr (le_max_left _ _)⟩
  refine IsEmbedding.of_leftInverse (f:=g) ?_ ?_ ?_
  · intro t
    apply Subtype.ext
    simp [g,growing,max_eq_right (show 0 ≤ t.val from t.property)]
  · unfold g; fun_prop
  · unfold growing; fun_prop

def shrinking (t : Ray) : ℝ := (growing t)⁻¹
theorem shrinking_pos (t : Ray) : 0 < shrinking t := inv_pos.mpr (growing_pos _)
theorem shrinking_le (t : Ray) : shrinking t ≤ 1 :=
  inv_le_one_of_one_le₀ (show 1 ≤ growing t from le_add_of_nonneg_right t.property)

theorem shrinking_emb : IsEmbedding shrinking := by
  let g (s : Ioi (0:ℝ)) : Ray := ⟨max 0 (s.val⁻¹-1),mem_Ici.mpr (le_max_left _ _)⟩
  let f := Set.codRestrict shrinking (Ioi 0) shrinking_pos
  have e : IsEmbedding f := by
    refine IsEmbedding.of_leftInverse (f:=g) ?_ ?_ ?_
    · intro t
      apply Subtype.ext
      simp [g,f,shrinking,growing,max_eq_right (show 0 ≤ t.val from t.property)]
    · apply Continuous.subtype_mk
      exact continuous_const.max ((continuous_subtype_val.inv₀
        (fun s : Ioi (0:ℝ) => (show 0 < s.val from s.property).ne')).sub continuous_const)
    · exact (growing_emb.continuous.inv₀ (fun t => (growing_pos t).ne')).subtype_mk _
  exact IsEmbedding.subtypeVal.comp e

def inward (x : Arm) : Disk := ⟨polar shrinking x,by
  rw [mem_closedBall,dist_zero_right,polar_norm shrinking_pos]
  exact shrinking_le _⟩
theorem inward_lip (x : Rim) : inward (lip x) = rim x := by
  apply Subtype.ext
  change (1 + (0:ℝ))⁻¹ • x.val = x.val
  simp

theorem inward_range : range inward = {center}ᶜ := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩ h
    have e : polar shrinking v = 0 := congrArg Subtype.val (show inward v = center from h)
    have k := polar_norm shrinking_pos v
    rw [e,norm_zero] at k
    exact (shrinking_pos _).ne k
  intro h
  have hn : 0 < ‖x.val‖ := norm_pos_iff.mpr (fun he => h (Subtype.ext he))
  have hl : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
  have ht : 0 ≤ ‖x.val‖⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hn |>.mpr hl)
  have hv : ‖x.val‖ ∈ range shrinking := by
    refine ⟨⟨_,ht⟩,?_⟩
    simp [shrinking,growing]
  obtain ⟨v,hv⟩ := (polar_mem shrinking_pos).mpr hv
  exact ⟨v,Subtype.ext hv⟩

theorem inward_open : IsOpenEmbedding inward := by
  refine ⟨(IsEmbedding.of_comp_iff (g:=Subtype.val) IsEmbedding.subtypeVal).mp
    (polar_emb shrinking_pos shrinking_emb),?_⟩
  rw [inward_range]
  exact isOpen_compl_singleton

theorem outward_mem {x : Euc 4} : x ∈ range (polar growing) ↔ 1 ≤ ‖x‖ := by
  rw [polar_mem growing_pos]
  constructor
  · rintro ⟨t,h⟩
    exact h ▸ show 1 ≤ growing t from le_add_of_nonneg_right t.property
  exact fun h => ⟨⟨_,sub_nonneg.mpr h⟩,by simp [growing]⟩

theorem outward_lip (x : Rim) : polar growing (lip x) = x.val := by
  change (1 + (0:ℝ)) • x.val = x.val
  simp

end SurfaceConcordance.Sum.Glue
