module

public import Brunnian.AppendixTube.Boundary
public import Brunnian.AppendixTube.Embedding
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Smooth embeddings of exterior faces

A smooth local inverse is obtained by applying the inverse of the
tube chart and normalizing the complex coordinate. This proves the
full smooth embedding statement in the ambient sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology TopologicalSpace Appendix Manifold
open scoped Manifold ContDiff

def normalized (w : ℂ) : ℂ := if w = 0 then 1 else ‖w‖⁻¹ • w

def project (w : ℂ) : Circle :=
  ⟨normalized w,mem_sphere_zero_iff_norm.mpr (by
    unfold normalized
    split
    · exact norm_one
    · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ‹w ≠ 0›)])⟩

@[simp] theorem project_val (z : Circle) : project z.val = z := by
  apply Subtype.ext
  change normalized z.val = z.val
  rw [normalized,ite_eq_right (Circle.coe_ne_zero z),Circle.norm_coe,inv_one,one_smul]

theorem project_smooth {w : ℂ} (h : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡 1) ∞ project w := by
  let _ : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  let U : Opens ℂ := ⟨{z | z ≠ 0},isOpen_ne_fun continuous_id continuous_const⟩
  have s : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun x : U => (project x.val).val) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := U) (f := fun y => (project y).val)).mpr
    have a : ContDiffAt ℝ ∞ id x.val := contDiffAt_id
    have e : x.val ≠ 0 := x.property
    apply (((ContDiffAt.norm ℝ a e).inv (norm_ne_zero_iff.mpr e)).smul a).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    change normalized z = ‖z‖⁻¹ • z
    exact ite_eq_right (show z ≠ 0 from hz)
  have t : ContMDiff 𝓘(ℝ,ℂ) (𝓡 1) ∞ (fun x : U => project x.val) :=
    s.codRestrict_sphere (fun x => (project x.val).property)
  exact (contMDiffAt_subtype_iff (U := U) (f := project)).mp (t ⟨w,h⟩)

namespace Tubes
variable {n m : ℕ} {L : Link n m} (T : Tubes L)

def faceBack (i : Fin m) (y : S (n+2)) : S n × Circle :=
  ((T.inverse i y).1,project (T.inverse i y).2)

theorem faceBack_left (i : Fin m) :
    LeftInverse (T.faceBack i) (Subtype.val ∘ T.face i) := by
  intro p
  simp only [faceBack,comp_apply,T.face_val,T.inverse_left,project_val]

theorem smooth_face (h : T.Smooth) (i : Fin m) :
    IsSmoothEmbedding ((𝓡 n).prod (𝓡 1)) (𝓡 (n+2)) ∞ (Subtype.val ∘ T.face i) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  refine product_embedding (IsEmbedding.subtypeVal.comp (T.face_emb i).isEmbedding)
    ?_ ?_ (T.faceBack_left i)
  · exact (h i).contMDiff.comp
      (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd))
  intro p
  have s := T.inverse_smooth h i (p.1,p.2.val)
  have ne : (T.inverse i (T.map i (p.1,p.2.val))).2 ≠ 0 := by
    rw [T.inverse_left]
    exact Circle.coe_ne_zero p.2
  exact s.fst.prodMk ((project_smooth ne).comp (T.map i (p.1,p.2.val))
    (f := fun y => (T.inverse i y).2) s.snd)

end Tubes
end Brunnian.AppendixTube
