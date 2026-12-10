import SignedCyclicCover
import MeridionalComparison
import EmbeddedSurfaces.Geometry.MeridianNaturality
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed

/-! Choice independence of the signed Alexander module, using one common
meridian calibration at an arbitrary sheet of the second cover. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.MeridianCover
open TauCeti Topology
open scoped unitInterval
variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k+2) X}
    (P Q : MeridianCover f oY oX)
    [LocallyPathConnectedSpace (OpenComplement f)]

private local instance (R : MeridianCover f oY oX) : MulAction (Multiplicative ℤ) R.total :=
  MulAction.compHom R.total (zpowersHom _ R.generator.val)

/-- The character of the second cover read at a lift of the first
cover's basepoint. -/
private def otherCharacter (v : Q.projection ⁻¹' {P.basepoint}) :
    FundamentalGroup (OpenComplement f) P.basepoint →* Multiplicative ℤ :=
  MulOpposite.opMulEquiv.symm.toMonoidHom.comp (Q.quotientCover.fundamentalGroupToMulOpposite v)

omit [LocallyPathConnectedSpace (OpenComplement f)] in
private theorem otherKernel (v : Q.projection ⁻¹' {P.basepoint}) :
    (otherCharacter P Q v).ker = (FundamentalGroup.mapOfEq ⟨Q.projection,Q.covering.continuous⟩ v.property).range := by
  have h := (Q.quotientCover.ker_fundamentalGroupToMulOpposite v).trans (Q.quotientCover.ker_monodromyPerm v)
  rw [← h]
  ext a
  change MulOpposite.unop _ = 1 ↔ _
  exact MulOpposite.unop_injective.eq_iff

/-- A homeomorphism over the identity intertwines the *positive* generators
when one lifted common meridian takes a chosen sheet to its positive translate. -/
theorem equivariant_of_common_meridian (v : Q.projection ⁻¹' {P.basepoint}) (γ : C(I,Q.total))
    (over : Q.projection ∘ γ = P.meridianPath) (start : γ 0 = v.val) (finish : γ 1 = Q.generator.val v.val) :
    ∃ e : P.total ≃ₜ Q.total, e (P.lift 0) = v.val ∧ Q.projection ∘ e = P.projection ∧
      ∀ z, e (P.generator.val z) = Q.generator.val (e z) := by
  let := P.covering.isLocalHomeomorph.locallyPathConnectedSpace
  let := Q.covering.isLocalHomeomorph.locallyPathConnectedSpace
  let χ := otherCharacter P Q v
  have hv : χ P.marking.meridian = Multiplicative.ofAdd 1 := by
    have eqn := Q.quotientCover.fundamentalGroupToMulOpposite_apply_mk_eq (e := v) (Γ := γ)
      (g := Multiplicative.ofAdd 1) over start (by
        change γ 1 = (Q.generator.val ^ (1:ℤ)) v.val
        simpa using finish)
    exact congrArg MulOpposite.unop eqn
  let traversed := MulOpposite.opMulEquiv.symm.toMonoidHom.comp χ.op
  have hu := P.traversalCharacter_unique traversed hv
  have chars : χ = P.character := MonoidHom.ext fun z => DFunLike.congr_fun hu (MulOpposite.op z)
  have ranges : (FundamentalGroup.mapOfEq ⟨P.projection,P.covering.continuous⟩ (rfl : P.projection (P.lift 0) = P.basepoint)).range =
      (FundamentalGroup.mapOfEq ⟨Q.projection,Q.covering.continuous⟩ v.property).range := by
    rw [FundamentalGroup.mapOfEq_rfl,← P.character_kernel,← otherKernel,← chars]
  obtain ⟨e,ev,eh⟩ := IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq
    P.covering Q.covering rfl v.property ranges
  have same : (fun t => e (P.lift t)) = γ := by
    apply Q.covering.eq_of_comp_eq (e.continuous.comp P.lift.continuous) γ.continuous _ 0 (ev.trans start.symm)
    exact funext (fun t => (congrFun eh (P.lift t)).trans (congrFun over t).symm)
  refine ⟨e,ev,eh,?_⟩
  have a0 := congrFun same 1
  have key : e (P.generator.val (P.lift 0)) = Q.generator.val (e (P.lift 0)) := by
    rw [ev,← P.endpoint,← finish]
    exact a0
  have he : (e ∘ P.generator.val) = (Q.generator.val ∘ e) := by
    apply Q.covering.eq_of_comp_eq (e.continuous.comp P.generator.val.continuous)
      (Q.generator.val.continuous.comp e.continuous) _ (P.lift 0) key
    funext x
    exact ((congrFun eh _).trans (congrFun P.generator.property _)).trans
      (((congrFun Q.generator.property _).trans (congrFun eh x)).symm)
  exact congrFun he

/-- One common positive meridian suffices for an integral Laurent-linear
isomorphism of the first homology groups of the two actual cyclic covers. -/
def moduleEquivOfCommonMeridian (v : Q.projection ⁻¹' {P.basepoint}) (γ : C(I,Q.total))
    (over : Q.projection ∘ γ = P.meridianPath) (start : γ 0 = v.val) (finish : γ 1 = Q.generator.val v.val) :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Q.AlexanderModule :=
  let h := equivariant_of_common_meridian P Q v γ over start finish
  equivariantModuleEquiv P Q h.choose h.choose_spec.2.2

end EmbeddedSurfaces.Geometry.MeridianCover
