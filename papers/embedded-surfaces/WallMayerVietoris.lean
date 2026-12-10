import MVRank
import EmbeddedSurfaces.Geometry.Statements
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Integral second homology of a two-open cover from the consecutive
geometric homomorphisms of its singular Mayer–Vietoris sequence. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
namespace EmbeddedSurfaces.WallMayerVietoris
abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] := (EmbeddedSurfaces.Geometry.integralHomology n).obj (TopCat.of X)
variable {X : Type} [TopologicalSpace X] {U V : Set X}
local notation "R" => ModuleCat.of ℤ ℤ
local notation "I₀" => ↥(U ∩ V)
private abbrev splitMap (n : ℕ) := SSet.mayerVietorisToBiprod R
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s:=U) (t:=V)))))
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V))))) n
private abbrev collectMap (n : ℕ) := SSet.mayerVietorisFromBiprod R
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n

private theorem coord_rank (n : ℕ) : Module.finrank ℤ (Fin n → ℤ) = n := by simp
private theorem double_rank (n : ℕ) : Module.finrank ℤ ((Fin n → ℤ) × (Fin n → ℤ)) = 2*n := by
  rw [Module.finrank_prod,coord_rank,two_mul]
private theorem pair_rank : Module.finrank ℤ (ℤ × ℤ)=2 := by simp [Module.finrank_prod]

attribute [-instance] AddCommGroup.toIntModule in
private def fromSequence {M A B C D E F : ModuleCat ℤ}
    (i : M ⟶ A) (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (e : E ⟶ F)
    (hi : Mono i) (he : Epi e)
    (ha : i.hom.range=a.hom.ker) (hb : a.hom.range=b.hom.ker)
    (hc : b.hom.range=c.hom.ker) (hd : c.hom.range=d.hom.ker) (hE : d.hom.range=e.hom.ker)
    (k g : ℕ) (aEq : A ≃ₗ[ℤ] (Fin k → ℤ)) (dEq : D ≃ₗ[ℤ] (Fin k → ℤ))
    (bEq : B ≃ₗ[ℤ] ((Fin g → ℤ) × (Fin g → ℤ))) (cEq : C ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (eEq : E ≃ₗ[ℤ] (ℤ × ℤ)) (fEq : F ≃ₗ[ℤ] ℤ) : ℤ ≃ₗ[ℤ] M := by
  let : Module.Free ℤ A := Module.Free.of_equiv aEq.symm
  let : Module.Finite ℤ A := Module.Finite.equiv aEq.symm
  let : Module.Finite ℤ B := Module.Finite.equiv bEq.symm
  let : Module.Finite ℤ C := Module.Finite.equiv cEq.symm
  let : Module.Finite ℤ D := Module.Finite.equiv dEq.symm
  let : Module.Finite ℤ E := Module.Finite.equiv eEq.symm
  have v := MVRank.rank_one i.hom a.hom b.hom c.hom d.hom e.hom
    ((ModuleCat.mono_iff_injective _).mp hi) ((ModuleCat.epi_iff_surjective _).mp he)
    ha hb hc hd hE k g (aEq.finrank_eq.trans (coord_rank k)) (bEq.finrank_eq.trans (double_rank g))
    (cEq.finrank_eq.trans (coord_rank _)) (dEq.finrank_eq.trans (coord_rank k))
    (eEq.finrank_eq.trans pair_rank) (fEq.finrank_eq.trans (Module.finrank_self ℤ))
  exact (Module.Basis.singleton Unit ℤ).equiv v.2.2.some (Equiv.refl _)

attribute [-instance] AddCommGroup.toIntModule in
/-- A generator of the integral second singular homology, expressed as a
linear isomorphism. All maps determining exactness are those of the given
open cover, including its actual connecting homomorphisms. -/
def topEquiv (oU : IsOpen U) (oV : IsOpen V) (all : U ∪ V = univ)
    (hU : IsZero (H 2 U)) (hV : IsZero (H 2 V)) (k g : ℕ)
    (Ione : H 1 I₀ ≃ₗ[ℤ] (Fin k → ℤ)) (Izero : H 0 I₀ ≃ₗ[ℤ] (Fin k → ℤ))
    (Uone : H 1 U ≃ₗ[ℤ] (Fin g → ℤ)) (Vone : H 1 V ≃ₗ[ℤ] (Fin g → ℤ))
    (Xone : H 1 X ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (Uzero : H 0 U ≃ₗ[ℤ] ℤ) (Vzero : H 0 V ≃ₗ[ℤ] ℤ) (Xzero : H 0 X ≃ₗ[ℤ] ℤ) :
    ℤ ≃ₗ[ℤ] H 2 X := by
  let dd (n : ℕ) := TopCat.mayerVietorisδ (X:=TopCat.of X) R oU oV all (n+1) n
  let one := (ModuleCat.biprodIsoProd (H 1 U) (H 1 V)).toLinearEquiv.trans (Uone.prodCongr Vone)
  let zero := (ModuleCat.biprodIsoProd (H 0 U) (H 0 V)).toLinearEquiv.trans (Uzero.prodCongr Vzero)
  let m := splitMap (U:=U) (V:=V)
  let j := collectMap (U:=U) (V:=V)
  have hi : Mono (dd 1) := (TopCat.mayerVietoris_exact₃ (X:=TopCat.of X) R oU oV all 2 1).mono_g
    (((biprod_isZero_iff _ _).mpr ⟨hU,hV⟩).eq_of_src _ _)
  have he : Epi (j 0) := TopCat.epi_mayerVietorisFromBiprod_zero (X:=TopCat.of X) R all
  exact fromSequence (M:=H 2 X) (A:=H 1 I₀) (B:= H 1 U ⊞ H 1 V) (C:=H 1 X) (D:=H 0 I₀)
    (E:=H 0 U ⊞ H 0 V) (F:=H 0 X) (dd 1) (m 1) (j 1) (dd 0) (m 0) (j 0) hi he
    (TopCat.mayerVietoris_exact₁ (X:=TopCat.of X) R oU oV all 2 1).moduleCat_range_eq_ker
    (TopCat.mayerVietoris_exact₂ (X:=TopCat.of X) R oU oV all 1).moduleCat_range_eq_ker
    (TopCat.mayerVietoris_exact₃ (X:=TopCat.of X) R oU oV all 1 0).moduleCat_range_eq_ker
    (TopCat.mayerVietoris_exact₁ (X:=TopCat.of X) R oU oV all 1 0).moduleCat_range_eq_ker
    (TopCat.mayerVietoris_exact₂ (X:=TopCat.of X) R oU oV all 0).moduleCat_range_eq_ker k g
    Ione Izero one Xone zero Xzero

end EmbeddedSurfaces.WallMayerVietoris
#print axioms EmbeddedSurfaces.WallMayerVietoris.topEquiv
