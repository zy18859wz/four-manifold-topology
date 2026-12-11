import SurfaceConcordance.Band
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Differential calculations for the explicit annular move, in coordinates
with a real lift of the angular variable. -/

namespace SurfaceConcordance.Band
noncomputable section
open Filter Topology
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev FourSpace := ℝ × ℝ × ℝ × ℝ

/-- Use a real angular coordinate. Reducing that first coordinate modulo one
recovers the exact `liftMove` on the circle cylinder. -/
def unwrappedMove (χ : ℝ → ℝ) (r ε L : ℝ) (p : Plane) : FourSpace :=
  (p.1, p.2, r * (1 - 2 * L * χ p.2), ε * L * χ p.2 * p.2)

theorem reduce_unwrappedMove (χ : ℝ → ℝ) (r ε L : ℝ) (p : Plane) :
    ((fun v : FourSpace => ((v.1 : UnitAddCircle), v.2)) (unwrappedMove χ r ε L p)) =
      liftMove χ r ε L ((p.1 : UnitAddCircle), p.2) := rfl

theorem unwrappedMove_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (r ε : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => unwrappedMove χ r ε z.1 z.2) := by
  unfold unwrappedMove
  fun_prop

theorem unwrappedMove_injective_derivative {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (r ε L : ℝ) (p : Plane) : Function.Injective (fderiv ℝ (unwrappedMove χ r ε L) p) := by
  let proj : FourSpace → Plane := fun v => (v.1,v.2.1)
  have hd : DifferentiableAt ℝ (unwrappedMove χ r ε L) p := by unfold unwrappedMove; fun_prop
  have hp : DifferentiableAt ℝ proj (unwrappedMove χ r ε L p) := by dsimp [proj]; fun_prop
  have h := fderiv_comp p hp hd
  change fderiv ℝ id p = _ at h
  rw [fderiv_id] at h
  exact Function.Injective.of_comp (f := fderiv ℝ proj (unwrappedMove χ r ε L p))
    (show Function.Injective (fun d => fderiv ℝ proj (unwrappedMove χ r ε L p)
      (fderiv ℝ (unwrappedMove χ r ε L) p d)) from
      fun a b hab => by simpa only [← ContinuousLinearMap.comp_apply, ← h,
        ContinuousLinearMap.id_apply] using hab)

def centerDerivative : Plane →L[ℝ] Plane :=
  (-((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem centerDerivative_apply (v : Plane) :
    centerDerivative v = (-2 * v.1, v.2 / 2) := by
  apply Prod.ext <;> simp [centerDerivative, smul_eq_mul]
  ring

/-- Fréchet derivative of the two collision equations at the unique exceptional
point, on any cutoff equal to one throughout the central plateau. -/
theorem residual_hasFDerivAt {χ : ℝ → ℝ} (flatχ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, χ s = 1) :
    HasFDerivAt (fun p : Plane => residual χ p.1 p.2) centerDerivative (1 / 2,0) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 / 2,0) : Plane))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 / 2,0) : Plane))
  have h : HasFDerivAt (fun p : Plane => (1 - 2 * p.1, p.1 * p.2))
      centerDerivative (1 / 2,0) := by
    simpa only [centerDerivative, Pi.mul_apply, Prod.fst, Prod.snd, zero_smul, add_zero]
      using (HasFDerivAt.const_sub (HasFDerivAt.const_mul hfst 2) 1).prodMk (HasFDerivAt.mul hfst hsnd)
  apply h.congr_of_eventuallyEq
  have hmem : {p : Plane | p.2 ∈ Set.Ioo (-1 : ℝ) 1} ∈ 𝓝 ((1 / 2,0) : Plane) :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds (by constructor <;> norm_num)
  filter_upwards [hmem] with p hp
  simp [residual, flatχ p.2 ⟨hp.1.le,hp.2.le⟩]

theorem residual_fderiv_bijective {χ : ℝ → ℝ} (flatχ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, χ s = 1) :
    Function.Bijective (fderiv ℝ (fun p : Plane => residual χ p.1 p.2) (1 / 2,0)) := by
  rw [(residual_hasFDerivAt flatχ).fderiv]
  have h : (centerDerivative : Plane → Plane) = centerLinearPart := by
    funext p
    exact centerDerivative_apply p
  rw [h]
  exact centerLinearPart.bijective

/-- Multiplication by the two positive normal-coordinate scale factors. -/
def coordinateScale (r ε : ℝ) : Plane →L[ℝ] Plane :=
  (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)

def normalHeight (χ : ℝ → ℝ) (r ε : ℝ) (b : ℝ × Plane) : Plane :=
  coordinateScale r ε (residual χ b.2.1 b.2.2)

/-- In real coordinates reordered as (angle, time, transverse parameter; u, v),
these are the graph and its deck translate, parametrized over the same base. -/
def positiveTrack (χ : ℝ → ℝ) (r ε : ℝ) (b : ℝ × Plane) := (b, normalHeight χ r ε b)
def negativeTrack (χ : ℝ → ℝ) (r ε : ℝ) (b : ℝ × Plane) := (b, -normalHeight χ r ε b)

theorem negativeTrack_normal (χ : ℝ → ℝ) (evenχ : ∀ s, χ (-s) = χ s)
    (r ε x L s : ℝ) :
    (negativeTrack χ r ε (x,L,s)).2 =
      ((deck (liftMove χ r ε L (((x - 1 / 2 : ℝ) : UnitAddCircle), -s))).2.2) := by
  apply Prod.ext <;> simp [negativeTrack, normalHeight, coordinateScale, residual, deck, liftMove,
    smul_eq_mul, evenχ, mul_assoc]

/-- At every lift of the exceptional circle the two track derivatives together
span the full five-dimensional tangent space. -/
theorem track_transverse_in_coordinates {χ : ℝ → ℝ} (flatχ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, χ s = 1)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (x : ℝ) (w : (ℝ × Plane) × Plane) :
    ∃ d₁ d₂ : ℝ × Plane,
      fderiv ℝ (positiveTrack χ r ε) (x, 1 / 2, 0) d₁ +
      fderiv ℝ (negativeTrack χ r ε) (x, 1 / 2, 0) d₂ = w := by
  let b : ℝ × Plane := (x,1 / 2,0)
  let D := (coordinateScale r ε).comp (centerDerivative.comp (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hd : HasFDerivAt (normalHeight χ r ε) D b :=
    by
      have hs : HasFDerivAt (Prod.snd : ℝ × Plane → Plane) (ContinuousLinearMap.snd ℝ ℝ Plane) b := hasFDerivAt_snd
      have hR : HasFDerivAt (fun z : Plane => residual χ z.1 z.2) centerDerivative b.2 := residual_hasFDerivAt flatχ
      exact (coordinateScale r ε).hasFDerivAt.comp b (hR.comp b hs)
  have hp := (hasFDerivAt_id b (𝕜 := ℝ)).prodMk hd
  have hm := (hasFDerivAt_id b (𝕜 := ℝ)).prodMk hd.neg
  have hD : Function.Surjective D := by
    intro y
    obtain ⟨v,hv⟩ := (residual_fderiv_bijective flatχ).surjective (y.1 / r, y.2 / ε)
    rw [(residual_hasFDerivAt flatχ).fderiv] at hv
    refine ⟨(0,v),?_⟩
    change coordinateScale r ε (centerDerivative v) = y
    rw [hv]
    ext <;> simp [coordinateScale, smul_eq_mul] <;> field_simp
  obtain ⟨d,hd'⟩ := hD ((1 / 2 : ℝ) • (w.2 + D w.1))
  refine ⟨d,w.1 - d,?_⟩
  change fderiv ℝ (fun z => (id z,normalHeight χ r ε z)) b d +
    fderiv ℝ (fun z => (id z,(-normalHeight χ r ε) z)) b (w.1 - d) = w
  rw [hp.fderiv, hm.fderiv]
  apply Prod.ext
  · change d + (w.1 - d) = w.1
    abel
  · change D d + -(D (w.1 - d)) = w.2
    rw [map_sub, hd']
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring

end
end SurfaceConcordance.Band
