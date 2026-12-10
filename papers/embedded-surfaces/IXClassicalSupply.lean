import IXQuotientVolume
import IXSignedMeridiansFree
import IXHyperClassification

/-! State the knot theorem on the open knot exterior, with its own unsigned
geometric volume. No choice of fundamental polyhedron, knot framing, or
positive generator appears in the realization assertion. -/
noncomputable section
set_option linter.style.haveILetI false
open Set Function Topology MeasureTheory OAI.AlgebraicTopology.VanKampen
open scoped MatrixGroups ENNReal
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian RimIncidence

/-- A complete oriented hyperbolic structure in the upper half-space
space-form convention. On an injective sheet its volume measure pulls
back to the ordinary upper half-space density. -/
def HyperbolicAbove (Y : Type) [TopologicalSpace Y] (n : ℕ) : Prop :=
  letI := borel Y
  let M:=Mobius.chart Mobius.standard
  ∃ Γ : Subgroup PSL(2,ℂ), IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧
    ∃ (e : Orbit (M.subgroupAction Γ) ≃ₜ Y) (ν : Measure Y),
      QuotientVolume.LocalVolume (e ∘ project (M.subgroupAction Γ)) hyperbolicVolume ν ∧
      (n:ℝ)<(ν univ).toReal

/-- Silver--Whitten 2.2(ii,iii). Either choice of infinite-cyclic generator
is allowed in defining the isomorphism class of the Alexander invariant. -/
def ClassicalSupply : Prop := ∀ (K : ClassicalKnot) (n : ℕ), ∃ L : ClassicalKnot,
  HyperbolicAbove (OpenComplement L.val) n ∧
    ∃ (x : OpenComplement L.val) (y : OpenComplement K.val)
      (m : Loops (OpenComplement L.val) x) (v : Loops (OpenComplement K.val) y),
      AbelianGenerator m ∧ AbelianGenerator v ∧ Nonempty (Derived m ≃ₗ[LaurentPolynomial ℤ] Derived v)

theorem HyperbolicAbove.region {Y : Type} [TopologicalSpace Y] {n : ℕ} (h : HyperbolicAbove Y n) :
    let M:=Mobius.chart Mobius.standard
    ∃ Γ : Subgroup PSL(2,ℂ), IsMulTorsionFree Γ ∧ ProperDeck M Γ ∧ RegionAbove M Γ n ∧
      Nonempty (Orbit (M.subgroupAction Γ) ≃ₜ Y) := by
  letI := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let M:=Mobius.chart Mobius.standard
  obtain ⟨Γ,tf,pr,e,ν,loc,big⟩:=h
  let r:=M.subgroupAction Γ
  letI:=Kleinian.action r
  letI : IsMulTorsionFree Γ:=tf
  letI : ProperlyDiscontinuousSMul Γ Upper:=pr
  letI : ContinuousConstSMul Γ Upper:=⟨fun g=>(r g).continuous⟩
  letI : IsCancelSMul Γ Upper:=isCancelSMul_iff_eq_one_of_smul_eq.mpr (free_of_proper r pr)
  letI : LocallyCompactSpace Upper := HyperJacobian.open_half.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have cov : IsQuotientCoveringMap (project r) Γ := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have cp:=cov.homeomorph_comp e
  letI : Nonempty Upper:=⟨⟨fun _=>1,one_pos⟩⟩
  obtain ⟨s,fd,mass⟩:=QuotientVolume.region cp loc
  exact ⟨Γ,tf,pr,⟨s,fd,mass ▸ big⟩,⟨e⟩⟩

theorem groups_of_classical (H : ClassicalSupply) : GroupRealization (Mobius.chart Mobius.standard) := by
  intro K n
  obtain ⟨L,above,words⟩:=H K n
  obtain ⟨Γ,tf,pr,bound,e⟩:=above.region
  exact ⟨L,Γ,tf,pr,bound,e,words⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.HyperbolicAbove.region
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.groups_of_classical
