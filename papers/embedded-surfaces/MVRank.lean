import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Integral rank and freeness at the left end of the seven-term
Mayer–Vietoris sequence used for the doubled page. -/
namespace EmbeddedSurfaces.MVRank
open Function LinearMap Module
variable {M A B C D E F : Type*}
variable [AddCommGroup M] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
variable [Module ℤ M] [Module ℤ A] [Module ℤ B] [Module ℤ C] [Module ℤ D] [Module ℤ E] [Module ℤ F]
variable [Module.Free ℤ A] [Module.Finite ℤ A] [Module.Finite ℤ B] [Module.Finite ℤ C]
  [Module.Finite ℤ D] [Module.Finite ℤ E]

attribute [-instance] AddCommGroup.toIntModule in
/-- Rank-nullity applied over the integers at each interior term. At the
left end freeness is inherited from the first ambient free module. -/
theorem rank_one (i : M →ₗ[ℤ] A) (a : A →ₗ[ℤ] B) (b : B →ₗ[ℤ] C) (c : C →ₗ[ℤ] D)
    (d : D →ₗ[ℤ] E) (e : E →ₗ[ℤ] F) (hi : Injective i) (he : Surjective e)
    (ha : i.range = a.ker) (hb : a.range = b.ker) (hc : b.range = c.ker)
    (hd : c.range = d.ker) (hE : d.range = e.ker)
    (k g : ℕ) (rA : finrank ℤ A=k) (rB : finrank ℤ B=2*g) (rC : finrank ℤ C=2*g)
    (rD : finrank ℤ D=k) (rE : finrank ℤ E=2) (rF : finrank ℤ F=1) :
    finrank ℤ M=1 ∧ Module.Finite ℤ M ∧ Nonempty (Basis Unit ℤ M) := by
  let j := LinearEquiv.ofInjective i hi
  let : Module.Finite ℤ M := Module.Finite.equiv j.symm
  let : Module.Free ℤ M := Module.Free.of_equiv j.symm
  have r₀ := j.finrank_eq
  have r₁ := a.finrank_range_add_finrank_ker
  have r₂ := b.finrank_range_add_finrank_ker
  have r₃ := c.finrank_range_add_finrank_ker
  have r₄ := d.finrank_range_add_finrank_ker
  have r₅ := e.finrank_range_add_finrank_ker
  rw [←ha] at r₁
  rw [←hb] at r₂
  rw [←hc] at r₃
  rw [←hd] at r₄
  rw [←hE,LinearMap.range_eq_top.mpr he,finrank_top] at r₅
  have one : finrank ℤ M = 1 := by omega
  exact ⟨one,inferInstance,⟨Module.basisUnique Unit one⟩⟩

end EmbeddedSurfaces.MVRank
#print axioms EmbeddedSurfaces.MVRank.rank_one
