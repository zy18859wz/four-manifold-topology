module

public import Brunnian.Framing.Change
public import Brunnian.AppendixTube.Glue

/-!
# Regularity on the inner tubes

The extended complex coordinate is exactly twice the normal coordinate
on the half-radius tube, hence smooth and submersive on its interior.
The rank argument differentiates the restriction to each normal plane.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function Manifold Appendix Topology Filter
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m} {T : AppendixTube.Tubes L} {i : Fin m}

def twice : ℂ →L[ℝ] ℂ := (2 : ℂ) • ContinuousLinearMap.id ℝ ℂ

@[simp] theorem twice_apply (w : ℂ) : twice w = 2*w := rfl

theorem smooth_inner (hT : ChartSmooth T) {F : S (n+2) → ℂ}
    (hF : ∀ u w, ‖w‖ ≤ (1/2 : ℝ) → F (T.map i (u,w)) = 2*w)
    (p : S n × ℂ) (hp : ‖p.2‖ < (1/2 : ℝ)) :
    ContMDiffAt (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ F (T.map i p) := by
  have hs : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ (fun q : S n × ℂ => twice q.2) :=
    twice.contDiff.contMDiff.comp contMDiff_snd
  apply (hs.contMDiffAt.comp _ ((hT i).2 p)).congr_of_eventuallyEq
  have hr : ‖(T.inverse i (T.map i p)).2‖ < (1/2 : ℝ) := by simpa using hp
  filter_upwards [T.inverse_right i p,
    (T.inverse_continuous i p).snd.norm.eventually (gt_mem_nhds hr)] with x hx hw
  exact (congrArg F hx.symm).trans (hF _ _ (le_of_lt hw))

theorem rank_inner (hT : ChartSmooth T) {F : S (n+2) → ℂ}
    (hF : ∀ u w, ‖w‖ ≤ (1/2 : ℝ) → F (T.map i (u,w)) = 2*w)
    (p : S n × ℂ) (hp : ‖p.2‖ < (1/2 : ℝ)) :
    Surjective (mvfderiv (𝓡 (n+2)) F (T.map i p)) := by
  let φ (z : ℂ) := T.map i (p.1,z)
  have hs : ContMDiff 𝓘(ℝ,ℂ) (𝓡 (n+2)) ∞ φ :=
    (hT i).1.comp (contMDiff_const.prodMk contMDiff_id)
  have he : F ∘ φ =ᶠ[𝓝 p.2] twice := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hp)] with w hw
    exact hF _ _ (le_of_lt hw)
  have hf : MDifferentiableAt (𝓡 (n+2)) 𝓘(ℝ,ℂ) F (φ p.2) :=
    (smooth_inner hT hF p hp).mdifferentiableAt (by simp)
  intro y
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm (y/2)
  refine ⟨mfderiv 𝓘(ℝ,ℂ) (𝓡 (n+2)) φ p.2 v,?_⟩
  have h := mvfderiv_comp_apply p.2 hf ((hs p.2).mdifferentiableAt (by simp)) v
  rw [← h,mvfderiv_eq_fderiv,he.fderiv_eq,twice.hasFDerivAt.fderiv]
  simp [v]
  ring

theorem regular_near_link (hT : ChartSmooth T) {F : S (n+2) → ℂ}
    (hF : ∀ u w, ‖w‖ ≤ (1/2 : ℝ) → F (T.map i (u,w)) = 2*w)
    {x : S (n+2)} (h : x ∈ L.component i) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ F y ∧
      Surjective (mvfderiv (𝓡 (n+2)) F y) := by
  obtain ⟨u,rfl⟩ := h
  rw [← T.core]
  let V := {p : S n × ℂ | ‖p.2‖ < (1/2 : ℝ)}
  have ho : IsOpen V := isOpen_lt continuous_snd.norm continuous_const
  have hv : (u,0) ∈ V := by simp [V]
  filter_upwards [((T.op i).isOpenMap _ ho).mem_nhds (mem_image_of_mem _ hv)] with y hy
  obtain ⟨p,hp,rfl⟩ := hy
  exact ⟨smooth_inner hT hF p hp,rank_inner hT hF p hp⟩

end Brunnian.Framing
