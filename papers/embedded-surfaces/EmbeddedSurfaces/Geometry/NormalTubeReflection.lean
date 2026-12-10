import EmbeddedSurfaces.Geometry.SmoothInverseGauge
import EmbeddedSurfaces.Geometry.RimMeridian

/-! The last tube can be oriented after the surgeries. Reflection fixes the
entire pushed surface and reverses each physical counterclockwise turn. -/
noncomputable section
open Set Topology ContinuousMap Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.ProductTube
open Rim.Cutoff
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
  (D : ProductTube f)
private def flip : (S × ℂ) ≃ₜ (S × ℂ) :=
  (Homeomorph.refl S).prodCongr Complex.conjCLE.toHomeomorph

def reflected : ProductTube f where
  chart := flip.toOpenPartialHomeomorph.trans D.chart
  full := by simp [D.full]
  zero x := by change D.chart (x,conj (0:ℂ))=_; simpa using D.zero x

theorem reflected_section : (reflected D).unitSection (ContinuousMap.const S 1)=D.unitSection (.const S 1) := by
  ext x
  change D.chart (x,conj (1:ℂ)) = D.chart (x,1)
  rw [map_one]

theorem reflected_turn (x : S) (t : unitInterval) :
    (reflected D).boundary (x,turn t) = D.boundary (x,turn.symm t) := by
  apply Subtype.ext
  change D.chart (x,conj (Circle.exp (2*Real.pi*t.val):Circle).val)=D.chart (x,(Circle.exp (2*Real.pi*(1-t.val)):Circle).val)
  rw [← Circle.coe_inv_eq_conj,← Circle.exp_neg,show 2*Real.pi*(1-t.val)=2*Real.pi + -(2*Real.pi*t.val) by ring]
  simp

theorem reflected_smooth {n m : ℕ} [ChartedSpace (Euclid n) S] [ChartedSpace (Euclid m) X]
    (hf : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 m) ∞ D.chart)
    (hi : ContMDiffOn (𝓡 m) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 m) ∞ (reflected D).chart ∧
    ContMDiffOn (𝓡 m) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (reflected D).chart.symm (reflected D).chart.target := by
  have smoothFlip : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ (fun x : S × ℂ => (x.1,conj x.2)) :=
    contMDiff_fst.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)
  refine ⟨hf.comp smoothFlip,?_⟩
  have targetEq : (reflected D).chart.target=D.chart.target := by simp [reflected]
  rw [targetEq]
  exact smoothFlip.comp_contMDiffOn hi

/-- A single terminal geometric disk comparison up to reversal suffices
to choose the normal coordinate. The outgoing section is kept pointwise. -/
theorem choose_turn {n m : ℕ} [ChartedSpace (Euclid n) S] [ChartedSpace (Euclid m) X]
    (hf : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 m) ∞ D.chart)
    (hi : ContMDiffOn (𝓡 m) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
    (x : S) (m₀ : C(unitInterval, OpenComplement f))
    (agrees : (∀ t, D.boundary (x,turn t)=m₀ t) ∨ (∀ t, D.boundary (x,turn.symm t)=m₀ t)) :
    ∃ B : ProductTube f, B.unitSection (.const S 1)=D.unitSection (.const S 1) ∧
      ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℂ)) (𝓡 m) ∞ B.chart ∧
      ContMDiffOn (𝓡 m) ((𝓡 n).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      ∀ t, B.boundary (x,turn t)=m₀ t := by
  rcases agrees with h|h
  · exact ⟨D,rfl,hf,hi,h⟩
  · exact ⟨reflected D,reflected_section D,(reflected_smooth D hf hi).1,(reflected_smooth D hf hi).2,
      fun t => (reflected_turn D x t).trans (h t)⟩
end EmbeddedSurfaces.Geometry.ProductTube
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reflected_turn
#print axioms EmbeddedSurfaces.Geometry.ProductTube.choose_turn
