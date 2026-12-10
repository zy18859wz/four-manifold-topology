import EmbeddedSurfaces.Geometry.Targets
import EmbeddedSurfaces.Algebra.Alexander
import Mathlib.Topology.Homotopy.Lifting

/-! The positive integral character of the actual complement fundamental group,
obtained from the action of its loops on a meridional covering. -/
noncomputable section

open CategoryTheory

namespace EmbeddedSurfaces.Geometry.MeridianCover

variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k+2) X}
  (P : MeridianCover f oY oX)

private local instance : MulAction (Multiplicative ℤ) P.total :=
  MulAction.compHom P.total (zpowersHom _ P.generator.val)

private lemma proj_translate (n : ℤ) (x : P.total) :
    P.projection ((P.generator.val ^ n) x) = P.projection x := by
  simpa only [Subgroup.coe_zpow, Function.comp_apply] using congrFun (P.generator ^ n).property x

/-- The action by powers of the chosen deck generator presents the complement
as the quotient of the covering space by the infinite cyclic group. -/
theorem quotientCover : IsQuotientCoveringMap P.projection (Multiplicative ℤ) where
  __ := P.covering.isQuotientMap P.onto
  continuous_const_smul n := (P.generator.val ^ n.toAdd).continuous
  apply_eq_iff_mem_orbit := by
    intro x y
    constructor
    · intro h
      obtain ⟨n, hn, _⟩ := P.fibers y x h.symm
      exact ⟨Multiplicative.ofAdd n, hn⟩
    · rintro ⟨g, rfl⟩
      exact proj_translate P g.toAdd y
  disjoint := by
    intro x
    obtain ⟨U, ho, hx, hinj⟩ := P.covering.isLocalHomeomorph.isLocallyInjective x
    refine ⟨U, ho.mem_nhds hx, ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hg⟩
    have h : (P.generator.val ^ g.toAdd) y = y :=
      hinj hg hy (proj_translate P g.toAdd y)
    exact (P.fibers y y rfl).unique h (show (P.generator.val ^ (0 : ℤ)) y = y by simp)

abbrev basepoint := P.projection (P.lift 0)

private def inFiber : P.projection ⁻¹' {P.basepoint} := ⟨P.lift 0, rfl⟩

/-- The positive oriented transverse loop based at the projection of the start of the lift. -/
def meridianPath : Path P.basepoint P.basepoint where
  toFun := P.projection ∘ P.lift
  continuous_toFun := P.covering.continuous.comp P.lift.continuous
  source' := rfl
  target' := by
    change P.projection (P.lift 1) = _
    rw [P.endpoint]
    exact congrFun P.generator.property _

/-- A character measures how far a lifted loop moves its starting sheet. Since the
deck group is abelian, passing from the opposite group involves no sign change. -/
def character : FundamentalGroup (OpenComplement f) P.basepoint →* Multiplicative ℤ :=
  MulOpposite.opMulEquiv.symm.toMonoidHom.comp
    (P.quotientCover.fundamentalGroupToMulOpposite P.inFiber)

/-- The geometric meridian lifts to exactly one step in the positive direction. -/
theorem character_meridian :
    P.character (FundamentalGroup.fromPath (.mk P.meridianPath)) = Multiplicative.ofAdd 1 := by
  have h : P.quotientCover.fundamentalGroupToMulOpposite P.inFiber
      (FundamentalGroup.fromPath (.mk P.meridianPath)) = MulOpposite.op (Multiplicative.ofAdd 1) :=
    P.quotientCover.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := P.lift) rfl rfl (by
      change P.lift 1 = (P.generator.val ^ (1 : ℤ)) (P.lift 0)
      simpa using P.endpoint)
  exact congrArg MulOpposite.unop h

/-- Actual character and signed based meridian of the complement group. -/
def marking : Alexander.Marking (FundamentalGroup (OpenComplement f) P.basepoint) where
  character := P.character
  meridian := FundamentalGroup.fromPath (.mk P.meridianPath)
  positive := P.character_meridian

/-- The image of the covering-space fundamental group is the kernel of the integral character. -/
theorem character_kernel :
    P.character.ker = (FundamentalGroup.map ⟨P.projection, P.covering.continuous⟩ (P.lift 0)).range := by
  have h := (P.quotientCover.ker_fundamentalGroupToMulOpposite P.inFiber).trans
    (P.quotientCover.ker_monodromyPerm P.inFiber)
  convert h using 1
  · ext x
    exact MulOpposite.unop_injective.eq_iff
  · congr 1
    ext x : 1
    let q : C(P.total, OpenComplement f) := ⟨P.projection, P.covering.continuous⟩
    change End.of (x.asHom.map q) = (FundamentalGroup.mapOfEq q (x := P.lift 0)
      (y := q (P.lift 0)) rfl) x
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The projection identifies the covering-space group with the character kernel. -/
def fundamentalGroupEquivKernel : FundamentalGroup P.total (P.lift 0) ≃* P.character.ker := by
  let m := FundamentalGroup.map ⟨P.projection, P.covering.continuous⟩ (P.lift 0)
  have hi : Function.Injective m := by
    intro a b h
    apply CategoryTheory.End.ext
    exact P.covering.injective_path_homotopic_map _ _ (congrArg CategoryTheory.End.asHom h)
  exact (MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr P.character_kernel.symm)

end EmbeddedSurfaces.Geometry.MeridianCover
