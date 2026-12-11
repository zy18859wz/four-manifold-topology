import SurfaceConcordance.SevenOrbit
import SurfaceConcordance.SevenRotateCorrection

/-! Move the actual circle action along the retained part of a sequence
of connected sums. The action need only exist on the protected orbits. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Geometric Band.Family Set CategoryTheory
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {N X W S : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace S]

/-- The terminal basepoint, where the correction is made, agrees
pointwise with the base used for the decomposition. -/
theorem terminal_factor (i : C(X,W)) (g : C(S,N × Ang)) (gi : Function.Injective g)
    (j : N × Ang → X) (K : Set (N × Ang)) (inj : InjOn j K) (cont : ContinuousOn j K)
    (whole : ∀ x θ, ((g x).1,θ) ∈ K)
    (g' : C(S,X)) (eq : ∀ x, j (g x) = g' x) (v : S)
    {y : N × Ang} (base : y = g v)
    {w : W} (a : Path w (i (g' v))) (ca : ∀ t, a t = w)
    (φ : FundamentalGroup (N × Ang) y →* FundamentalGroup W w)
    (hi : Function.Injective φ)
    (h : CarriesLoops (i ∘ j) K φ) (H : Subgroup (FundamentalGroup N y.1))
    (surf : surfaceImage (i.comp g') v a =
      ((H.prod (⊥ : Subgroup (FundamentalGroup Ang y.2))).map
        (assemble y).toMonoidHom).map φ) {Old : Subgroup (FundamentalGroup W w)}
    (image : φ.range = Old) :
    ∃ ρ : (FundamentalGroup N y.1 × FundamentalGroup Ang y.2) →*
          FundamentalGroup W ((i.comp g') v),
      Function.Injective ρ ∧
      (FundamentalGroup.map (i.comp g') v).range =
        (H.prod (⊥ : Subgroup (FundamentalGroup Ang y.2))).map ρ ∧
      (∀ b, ∃ R : Track g' g', Function.Injective R.map ∧
        endTrace v (R.intoAmbient i) = ρ (1,b)) ∧
      ∀ e : w = (i.comp g') v, e ▸ Old = ρ.range := by
  have ew : w = i (g' v) := (ca 1).symm.trans a.target
  subst w
  have e : a = Path.refl (i (g' v)) := Path.ext (funext ca)
  subst a
  let ρ := φ.comp (assemble y).toMonoidHom
  refine ⟨ρ,hi.comp (assemble y).injective,?_,
    orbit_in_sum i g gi j K inj cont whole g' eq v base φ h,?_⟩
  · unfold surfaceImage at surf
    erw [map_at_refl,Subgroup.map_map] at surf
    exact surf
  · intro e
    change Old = ρ.range
    rw [← image]
    ext b
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨u,rfl⟩ := (assemble y).surjective x
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨assemble y u,rfl⟩
end SurfaceConcordance.GraphBuild.Separation.Rotate
