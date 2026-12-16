module

public import Brunnian.Bouquet.CategoryBase

/-!
# Two based contractions on a sphere

Stereographic projection contracts the complement of any point distinct
from the chosen basepoint. Two choices of the omitted point give a cover.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Appendix Set Function Topology unitInterval

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x c : ↥(Metric.sphere (0 : V) 1)}

/-- Contract the punctured sphere to its marked point by affine
interpolation in a stereographic chart. -/
def sphereShrink (h : x ≠ c) : Shrink x := by
  let p := stereographic (norm_eq_of_mem_sphere c)
  have hs : p.source = {c}ᶜ := stereographic_source _
  have hx : x ∈ p.source := by rwa [hs, mem_compl_iff, mem_singleton_iff]
  refine ⟨p.source, p.open_source, hx,
    fun z => p.symm ((1 - z.1.val) • (p z.2 - p x) + p x), ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun z : I × ↥(Metric.sphere (0 : V) 1) => p z.2)
        (Prod.snd ⁻¹' p.source) :=
      p.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz)
    have ht : Continuous (fun z : I × ↥(Metric.sphere (0 : V) 1) => 1 - z.1.val) := by
      fun_prop
    apply (isOpenEmbedding_stereographic_symm (norm_eq_of_mem_sphere c)).continuous.comp_continuousOn
    exact (ht.continuousOn.smul (hc.sub continuousOn_const)).add continuousOn_const
  · intro y hy
    simp [p.left_inv hy]
  · intro y _
    simp [p.left_inv hx]
  · intro t
    simp [p.left_inv hx]

theorem sphere_patches {d : ↥(Metric.sphere (0 : V) 1)}
    (hc : x ≠ c) (hd : x ≠ d) (hne : c ≠ d) : TwoPatches x := by
  refine ⟨sphereShrink hc, sphereShrink hd, fun z => ?_⟩
  change z ∈ (stereographic (norm_eq_of_mem_sphere c)).source ∨
    z ∈ (stereographic (norm_eq_of_mem_sphere d)).source
  rw [stereographic_source, stereographic_source]
  exact or_iff_not_imp_left.mpr fun h => (not_ne_iff.mp h).symm ▸ hne

end Sphere

theorem pole_patches (n : ℕ) : TwoPatches (pole (n+1)) := by
  let c : S (n+1) := ⟨EuclideanSpace.single 1 1, by simp⟩
  apply sphere_patches (c := c) (d := -c) _ _ (ne_neg_of_mem_unit_sphere ℝ c)
  · intro h
    have := congrArg (fun z : S (n+1) => z.val 0) h
    simp [pole, c] at this
  · intro h
    have := congrArg (fun z : S (n+1) => z.val 0) h
    simp [pole, c] at this

theorem circle_patches : TwoPatches (1 : Circle) := by
  let c : ↥(Metric.sphere (0 : ℂ) 1) := ⟨Complex.I, by simp⟩
  let x : ↥(Metric.sphere (0 : ℂ) 1) := ⟨1, by simp⟩
  apply sphere_patches (x := x) (c := c) (d := -c) _ _ (ne_neg_of_mem_unit_sphere ℝ c)
  · intro h
    have := congrArg (fun z : ↥(Metric.sphere (0 : ℂ) 1) => z.val.re) h
    simp [x,c] at this
  · intro h
    have := congrArg (fun z : ↥(Metric.sphere (0 : ℂ) 1) => z.val.re) h
    simp [x,c] at this

end Brunnian.Bouquet
