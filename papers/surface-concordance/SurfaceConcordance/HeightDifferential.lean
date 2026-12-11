import SurfaceConcordance.GenericTracks
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.FieldSimp

/-! Differential of the actual map (A,h). A nonzero height derivative along
the one-dimensional coincidence kernel gives the missing normal direction. -/
noncomputable section
namespace SurfaceConcordance.Raised
open scoped Manifold ContDiff
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

theorem paired_surjective (B : U →ₗ[ℝ] V) (d : U →ₗ[ℝ] ℝ) (hb : Function.Surjective B) :
    Function.Surjective (B.prod d) ↔ ∃ k, B k = 0 ∧ d k ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := h (0,1)
    exact ⟨k,congrArg Prod.fst e,fun n => one_ne_zero ((congrArg Prod.snd e).symm.trans n)⟩
  · rintro ⟨k,bk,dk⟩ ⟨v,s⟩
    obtain ⟨x,bx⟩ := hb v
    refine ⟨x + ((s-d x)/d k) • k,Prod.ext ?_ ?_⟩
    · change B (_ + _) = v
      simp [bx,bk]
    · change d (_ + _) = s
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ dk]
      abel

theorem paired_injective (B : U →ₗ[ℝ] V) (d : U →ₗ[ℝ] ℝ) :
    Function.Injective (B.prod d) ↔ ∀ k, B k = 0 → d k = 0 → k = 0 := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  exact ⟨fun h k e1 e2 => h k (Prod.ext e1 e2),fun h k hk =>
    h k (congrArg Prod.fst hk) (congrArg Prod.snd hk)⟩

variable {E F H K P Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace P] [TopologicalSpace Y] [ChartedSpace H P] [ChartedSpace K Y]
  {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ F K}

def modelDerivative (J : ModelWithCorners ℝ E H) (J' : ModelWithCorners ℝ F K) (a : P → Y) (x : P) : E →ₗ[ℝ] F :=
  (mfderiv J J' a x).toLinearMap

theorem height_differential (a : P → Y) (h : P → ℝ) (x : P)
    (sa : MDifferentiableAt J J' a x) (sh : MDifferentiableAt J 𝓘(ℝ) h x) :
    Function.Injective (mfderiv J (J'.prod 𝓘(ℝ)) (fun z => (a z,h z)) x) ↔
      ∀ k, mfderiv J J' a x k = 0 → mfderiv J 𝓘(ℝ) h x k = 0 → k = 0 := by
  rw [mfderiv_prodMk sa sh]
  exact paired_injective _ _

/-- Transversality of the raised pair in terms of two evaluations from an
arbitrary common parameter manifold. In the application P is the deleted
source square and d is the differential of the height difference. -/
theorem height_normal (a b : P → Y) (h l : P → ℝ) (x : P)
    (sa : MDifferentiableAt J J' a x) (sb : MDifferentiableAt J J' b x)
    (sh : MDifferentiableAt J 𝓘(ℝ) h x) (sl : MDifferentiableAt J 𝓘(ℝ) l x)
    (reg : NormalSurjective J J' a b x) :
    NormalSurjective J (J'.prod 𝓘(ℝ)) (fun z => (a z,h z)) (fun z => (b z,l z)) x ↔
      ∃ k, (show F from mfderiv J J' a x k) = mfderiv J J' b x k ∧
        mfderiv J 𝓘(ℝ) h x k ≠ mfderiv J 𝓘(ℝ) l x k := by
  let B : E →ₗ[ℝ] F := modelDerivative J J' a x - modelDerivative J J' b x
  let d : E →ₗ[ℝ] ℝ := modelDerivative J 𝓘(ℝ) h x - modelDerivative J 𝓘(ℝ) l x
  unfold NormalSurjective
  rw [mfderiv_prodMk sa sh,mfderiv_prodMk sb sl]
  change Function.Surjective (B.prod d) ↔ _
  rw [paired_surjective B d reg]
  constructor
  · rintro ⟨k,hk,hd⟩
    exact ⟨k,sub_eq_zero.mp (show (modelDerivative J J' a x k) - modelDerivative J J' b x k = 0 from hk),
      fun e => hd (sub_eq_zero.mpr (show modelDerivative J 𝓘(ℝ) h x k = modelDerivative J 𝓘(ℝ) l x k from e))⟩
  · rintro ⟨k,hk,hd⟩
    exact ⟨k,sub_eq_zero.mpr (show modelDerivative J J' a x k = modelDerivative J J' b x k from hk),
      fun e => hd (sub_eq_zero.mp (show modelDerivative J 𝓘(ℝ) h x k - modelDerivative J 𝓘(ℝ) l x k = 0 from e))⟩
end SurfaceConcordance.Raised
