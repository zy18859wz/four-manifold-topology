import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-! The final Mayer–Vietoris cokernel computation in Proposition 15.1(ii). -/

namespace EmbeddedSurfaces.EdgeCokernel

variable {R A K Q : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup K] [Module R K]
  [AddCommGroup Q] [Module R Q]

/-- The two inclusions of the edge, with opposite signs. -/
def difference (u : Q →ₗ[R] A) : Q →ₗ[R] A × K × Q :=
  u.prod ((0 : Q →ₗ[R] K).prod (-LinearMap.id))

/-- Collapse the extra circle using the old-side inclusion. -/
def collapse (u : Q →ₗ[R] A) : A × K × Q →ₗ[R] A × K where
  toFun x := (x.1 + u x.2.2, x.2.1)
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

theorem ker_collapse (u : Q →ₗ[R] A) :
    LinearMap.ker (collapse (K := K) u) = LinearMap.range (difference (K := K) u) := by
  ext ⟨a, k, q⟩
  change (a + u q, k) = 0 ↔ ∃ s : Q, (u s, (0 : K), -s) = (a, k, q)
  constructor
  · intro h
    have ha : a + u q = 0 := congrArg Prod.fst h
    have hk : k = 0 := congrArg Prod.snd h
    refine ⟨-q, ?_⟩
    simp [eq_neg_of_add_eq_zero_left ha, hk]
  · rintro ⟨s, hs⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hs |>.imp_right Prod.mk.inj
    simp

/-- Over the Laurent ring this removes the external circle summand without
imposing any relation on the original Alexander module. -/
noncomputable def cokernelEquiv (u : Q →ₗ[R] A) :
    ((A × K × Q) ⧸ LinearMap.range (difference (K := K) u)) ≃ₗ[R] A × K :=
  (Submodule.quotEquivOfEq _ _ (ker_collapse u).symm).trans
    ((collapse u).quotKerEquivOfSurjective (fun ⟨a, k⟩ => ⟨(a, k, 0), by simp [collapse]⟩))

end EmbeddedSurfaces.EdgeCokernel
