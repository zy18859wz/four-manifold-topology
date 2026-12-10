import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.GroupTheory.NoncommCoprod

/-! Push-offs in a parametrized product boundary, as maps of actual fundamental groups. -/

noncomputable section
namespace EmbeddedSurfaces.PushOff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
abbrev Circle := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Pair two based loops coordinatewise, with the fundamental group convention of Mathlib. -/
def pairLoops (p : S) (b : Circle) :
    FundamentalGroup S p × FundamentalGroup Circle b →* FundamentalGroup (S × Circle) (p,b) where
  toFun z := .of (Path.Homotopic.prod z.1.asHom z.2.asHom)
  map_one' := rfl
  map_mul' x y := by
    exact congrArg CategoryTheory.End.of
      (Path.Homotopic.comp_prod_eq_prod_comp y.1.asHom y.2.asHom x.1.asHom x.2.asHom).symm

variable (ι : C(S × Circle, E)) (p : S) (b : Circle)

/-- Apply the product boundary parametrization to a pair of loops. -/
def boundaryMap := (FundamentalGroup.map ι (p,b)).comp (pairLoops p b)

/-- The constant-section push-off. -/
def pushOff := (boundaryMap ι p b).comp (MonoidHom.inl _ _)

/-- The meridian corresponds to winding number positive one. -/
def meridian := boundaryMap ι p b (1, (AddCircle.windingNumberIso b).symm (.ofAdd 1))

theorem commute (γ : FundamentalGroup S p) : Commute (pushOff ι p b γ) (meridian ι p b) :=
  (MonoidHom.commute_inl_inr γ ((AddCircle.windingNumberIso b).symm (.ofAdd 1))).map
    (boundaryMap ι p b)

/-- The peripheral image of any pair is the constant-section push-off
multiplied by a meridian power, with exponent the circle winding. -/
theorem boundary_formula (γ : FundamentalGroup S p) (fiberLoop : FundamentalGroup Circle b) :
    boundaryMap ι p b (γ, fiberLoop) = pushOff ι p b γ * meridian ι p b ^ AddCircle.windingNumber fiberLoop := by
  let w := AddCircle.windingNumberIso b
  have hg : w.symm (Multiplicative.ofAdd 1) ^ AddCircle.windingNumber fiberLoop = fiberLoop := by
    apply w.injective
    rw [map_zpow, w.apply_symm_apply]
    apply (show Function.Injective (@Multiplicative.toAdd ℤ) from fun _ _ h => h)
    simp [w, AddCircle.windingNumber]
  change _ = boundaryMap ι p b (γ, 1) * (boundaryMap ι p b (1, _)) ^ _
  rw [← map_zpow, ← map_mul]
  apply congrArg
  exact Prod.ext (by simp) (by simpa using hg.symm)

/-- Push-off along the graph of a circle-valued section, directly induced
by the actual continuous map into the exterior. -/
def sectionPushOff (a : C(S, Circle)) :=
  FundamentalGroup.map (ι.comp ((ContinuousMap.id S).prodMk a)) p

theorem graph_formula (a : C(S, Circle)) (γ : FundamentalGroup S p) :
    sectionPushOff ι p a γ =
      pushOff ι p (a p) γ * meridian ι p (a p) ^
        AddCircle.windingNumber (FundamentalGroup.map a p γ) := by
  rw [← boundary_formula]
  obtain ⟨γ⟩ := γ
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

end EmbeddedSurfaces.PushOff
