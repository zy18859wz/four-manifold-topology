module

public import Brunnian.Germs.Direct
public import Brunnian.Satellite.Orientation
public import Mathlib.Tactic.FinCases

/-!
# The tangential reflection in the connected sum

Reflecting the first tangential coordinate fixes the normal meridian
orientation. Reflecting the first normal coordinate reverses it and
fails the meridian condition for both signs of the surface chart.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs.Reflection
open KnotUnits Function Set
open scoped ContDiff

def r (x : V) : V := fun i => if i = 2 then -x i else x i

def flip : Block := (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
def normalFlip : Op := flip.prodMap (ContinuousLinearMap.id ℝ Axis)
def tangentFlip : Op := (ContinuousLinearMap.id ℝ Axis).prodMap flip

theorem write_t (x : Space) : write (tangentFlip x) = r (write x) := by
  funext i
  fin_cases i <;> rfl

theorem write_n (x : Space) : write (normalFlip x) = NormalChart.mirror (write x) := by
  funext i
  fin_cases i <;> rfl

theorem reflective : IsEmb r (disk 4) (disk 4) := by
  have h : MapsTo r (disk 4) (disk 4) := by
    intro x hx
    refine ⟨fun i hi => ?_,?_⟩
    · simp [r,show i ≠ 2 by omega,hx.1 i hi]
    · simpa [r,Stereo.sq4] using hx.2
  have c : ContDiff ℝ ∞ r := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 2 <;> simp [r,hi] <;> fun_prop
  refine ⟨h,.of_contDiff c,r,?_,.of_contDiff c⟩
  intro x _
  funext i
  by_cases hi : i = 2 <;> simp [r,hi]

variable {X : Four} {K : Tubed X} {b : V → V} {f : Space → V} {s : ℝ}

theorem reparametrize (h : InTube K b f) (L : Op) (R : V → V)
    (q : ∀ x, write (L x) = R (write x)) : InTube K (b ∘ R) (f ∘ L) := by
  obtain ⟨U,o,z,m,p⟩ := h
  refine ⟨L ⁻¹' U,o.preimage L.continuous,by simpa using z,
    m.comp L.contDiff.contDiffOn (fun _ hx => hx),?_⟩
  intro x hx
  obtain ⟨a,e⟩ := p _ hx
  rw [q] at e
  exact ⟨a,e⟩

theorem composition (h : InTube K b f) (L : Op) :
    fderiv ℝ (f ∘ L) 0 = (fderiv ℝ f 0).comp L := by
  obtain ⟨U,o,z,m,_⟩ := h
  have d : HasFDerivAt f (fderiv ℝ f 0) (L 0) := by
    rw [map_zero]
    exact ((m.contDiffAt (o.mem_nhds z)).differentiableAt (by simp)).hasFDerivAt
  exact (d.comp _ L.hasFDerivAt).fderiv

theorem tangent_values (h : InTube K b f) :
    normalDet (f ∘ tangentFlip) = normalDet f ∧
    surfaceDet (f ∘ tangentFlip) = -surfaceDet f := by
  simp only [normalDet,surfaceDet,comp_apply,composition h,map_zero,ContinuousLinearMap.comp_apply]
  rw [show tangentFlip n₁ = n₁ from by ext <;> simp [tangentFlip,n₁,flip],
      show tangentFlip n₂ = n₂ from by ext <;> simp [tangentFlip,n₂,flip]]
  refine ⟨rfl,?_⟩
  rw [show tangentFlip t₁ = -t₁ from by ext <;> simp [tangentFlip,t₁,flip],
      show tangentFlip t₂ = t₂ from by ext <;> simp [tangentFlip,t₂,flip],map_neg]
  simp only [area,Pi.neg_apply]
  ring

theorem normal_values (h : InTube K b f) :
    normalDet (f ∘ normalFlip) = -normalDet f ∧
    surfaceDet (f ∘ normalFlip) = surfaceDet f := by
  simp only [normalDet,surfaceDet,comp_apply,composition h,map_zero,ContinuousLinearMap.comp_apply]
  rw [show normalFlip t₁ = t₁ from by ext <;> simp [normalFlip,t₁,flip],
      show normalFlip t₂ = t₂ from by ext <;> simp [normalFlip,t₂,flip]]
  refine ⟨?_,rfl⟩
  rw [show normalFlip n₁ = -n₁ from by ext <;> simp [normalFlip,n₁,flip],
      show normalFlip n₂ = n₂ from by ext <;> simp [normalFlip,n₂,flip],map_neg]
  simp only [Pi.neg_apply]
  ring

theorem right_chart (h : DirectBall s K b) : DirectBall (-s) K (b ∘ r) := by
  obtain ⟨cut,f,k,a,d⟩ := h
  refine ⟨fun x hx => cut _ (reflective.maps hx),_,reparametrize k _ _ write_t,?_⟩
  obtain ⟨n,t⟩ := tangent_values k
  rw [Signs,n,t,neg_mul_neg]
  exact ⟨a,d⟩

theorem wrong_meridian (h : DirectBall s K b) (t : ℝ) :
    ¬ DirectBall t K (b ∘ NormalChart.mirror) := by
  obtain ⟨_,f,k,a,_⟩ := h
  rintro ⟨_,g,j,m⟩
  have n := ((j.signs (reparametrize k _ _ write_n) t).mp m).1
  rw [(normal_values k).1] at n
  exact (not_lt_of_ge a.le) (neg_pos.mp n)

theorem square (x : V) : r (r x) = x := by
  funext j
  by_cases hj : j = 2 <;> simp [r,hj]

theorem reparametrize_iff :
    DirectBall (-s) K (b ∘ r) ↔ DirectBall s K b := by
  refine ⟨fun h => ?_,right_chart⟩
  have q := right_chart h
  rw [neg_neg,show (b ∘ r) ∘ r = b from funext (fun x => congrArg b (square x))] at q
  exact q

end Brunnian.Germs.Reflection
