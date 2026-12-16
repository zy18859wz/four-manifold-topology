module

public import Brunnian.AppendixTube.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integer changes of framing

The normal disk is rotated k times as the base of a solid torus
traverses its circle. The same formula works on the whole normal
plane. It is a diffeomorphism fixing the zero section pointwise.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function Manifold Appendix
open scoped Manifold ContDiff

def circleSphere : Circle ≃ₜ S 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔
      Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
    simp

def start : S 1 := circleSphere 1

theorem smooth_coordinate :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (circleSphere.symm : S 1 → Circle) := by
  let _ : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  let _ : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞
      (fun x : S 1 => Complex.orthonormalBasisOneI.repr.symm x.val) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere
  exact h.codRestrict_sphere (fun x => (circleSphere.symm x).property)

def rot (k : ℤ) (x : S 1) : Circle := circleSphere.symm x ^ k

@[simp] theorem rot_start (k : ℤ) : rot k start = 1 := by simp [rot,start]

theorem smooth_rot (k : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ (rot k) := by
  unfold rot
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact smooth_coordinate.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (smooth_coordinate.pow (n+1)).inv

def spin (k : ℤ) (p : S 1 × ℂ) : S 1 × ℂ :=
  (p.1,(rot k p.1 : ℂ) * p.2)

theorem smooth_spin (k : ℤ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ,ℂ)) ((𝓡 1).prod 𝓘(ℝ,ℂ)) ∞ (spin k) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun x => (rot k x : ℂ)) :=
    contMDiff_coe_sphere.comp (smooth_rot k)
  have mul : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ × ℂ => z.1 * z.2) := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul,fun _ _ => contDiff_mul.contDiffOn⟩
  exact contMDiff_fst.prodMk (mul.comp ((h.comp contMDiff_fst).prodMk contMDiff_snd))

@[simp] theorem spin_core (k : ℤ) (u : S 1) : spin k (u,0) = (u,0) := by simp [spin]

@[simp] theorem spin_norm (k : ℤ) (p : S 1 × ℂ) : ‖(spin k p).2‖ = ‖p.2‖ := by
  simp [spin]

theorem spin_inverse (k : ℤ) : LeftInverse (spin (-k)) (spin k) := by
  rintro ⟨x,z⟩
  have h : (rot (-k) x : ℂ) * (rot k x : ℂ) = 1 := by
    rw [← Circle.coe_mul]
    simp [rot]
  change (x,(rot (-k) x : ℂ) * ((rot k x : ℂ) * z)) = _
  rw [← mul_assoc,h,one_mul]

def diskTwist (k : ℤ) :
    (S 1 × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ,ℂ),(𝓡 1).prod 𝓘(ℝ,ℂ)⟯ (S 1 × ℂ) where
  toFun := spin k
  invFun := spin (-k)
  left_inv := spin_inverse k
  right_inv := by
    change LeftInverse (spin k) (spin (-k))
    simpa using spin_inverse (-k)
  contMDiff_toFun := smooth_spin k
  contMDiff_invFun := smooth_spin (-k)

def twist (k : ℤ) : C(S 1 × Circle,S 1 × Circle) :=
  ⟨fun p => (p.1,rot k p.1 * p.2),
    continuous_fst.prodMk (((smooth_rot k).continuous.comp continuous_fst).mul continuous_snd)⟩

@[simp] theorem twist_fiber (k : ℤ) (z : Circle) : twist k (start,z) = (start,z) := by
  change (start,rot k start * z) = _
  rw [rot_start,one_mul]

theorem diskTwist_on_face (k : ℤ) (p : S 1 × Circle) :
    diskTwist k (p.1,p.2.val) = ((twist k p).1,((twist k p).2 : ℂ)) := rfl

end Brunnian.Framing
