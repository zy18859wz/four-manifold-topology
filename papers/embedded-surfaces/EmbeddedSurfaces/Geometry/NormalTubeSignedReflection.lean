import EmbeddedSurfaces.Geometry.NormalTubeReflection
import EmbeddedSurfaces.Geometry.SeedHorizontalBank

/-! Reversing the terminal normal coordinate changes the signed character by
negation on the same exterior and keeps the full section in its kernel. -/
noncomputable section
open Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.ProductTube
open Rim.Cutoff RimIncidence Seed.HorizontalBank
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X} (D : ProductTube f)

private theorem loop_meridian {Y : Type} [TopologicalSpace Y] (v : C(Circle,Y)) :
    meridian v 1=toLoop (.mk (turn.map v.continuous)) := by
  unfold meridian
  rw [←winding_turn,MulEquiv.symm_apply_apply]
  rfl

private theorem reversed_path {Y : Type} [TopologicalSpace Y] {x y : Y} (e : x=y)
    (u : Path x x) (v : Path y y) (h : ∀ t, u t=v.symm t) :
    castGroup e (toLoop (.mk u))=(toLoop (.mk v))⁻¹ := by
  subst y
  have eqn : u=v.symm := Path.ext (funext h)
  rw [eqn]
  rfl

private theorem section_cast {Y : Type} [TopologicalSpace Y] (a b : C(S,Y)) (eqn : a=b) (x : S)
    (v : Loops S x) : castGroup (congrArg (fun u : C(S,Y) => u x) eqn) (onLoops a x v)=onLoops b x v := by
  subst b
  rfl

theorem reflected_base (x : S) : (reflected D).boundary (x,1)=D.boundary (x,1) :=
  congrArg (fun v : C(S,OpenComplement f) => v x) (reflected_section D)

theorem reflected_meridian (x : S) :
    castGroup (reflected_base D x) (Boundary.meridian (reflected D).boundary x)=(Boundary.meridian D.boundary x)⁻¹ := by
  unfold Boundary.meridian
  rw [loop_meridian,loop_meridian]
  exact reversed_path (reflected_base D x) _ _ (reflected_turn D x)

/-- Reversing the normal plane reverses the integral character on all
elements under the common basepoint identification. Its new meridian has
the old positive value, and every section word that was null stays null. -/
theorem reflected_character (x : S) (χ : Loops (OpenComplement f) (D.boundary (x,1)) →* Zc) :
    ∃ η : Loops (OpenComplement f) ((reflected D).boundary (x,1)) →* Zc,
      (∀ v, η v=(χ (castGroup (reflected_base D x) v))⁻¹) ∧
      η (Boundary.meridian (reflected D).boundary x)=χ (Boundary.meridian D.boundary x) ∧
      ∀ v : Loops S x, η (onLoops ((reflected D).unitSection (.const S 1)) x v)=
        (χ (onLoops (D.unitSection (.const S 1)) x v))⁻¹ := by
  let neg : Zc →* Zc := {toFun := fun z => z⁻¹, map_one' := inv_one, map_mul' := fun u v => mul_inv _ _}
  let η := neg.comp (χ.comp (castGroup (reflected_base D x)).toMonoidHom)
  refine ⟨η,fun _ => rfl,?_,?_⟩
  · exact (congrArg (fun z => (χ z)⁻¹) (reflected_meridian D x)).trans (by simp)
  · intro v
    exact congrArg (fun z => (χ z)⁻¹) (section_cast _ _ (reflected_section D) x v)

end EmbeddedSurfaces.Geometry.ProductTube
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reflected_meridian
#print axioms EmbeddedSurfaces.Geometry.ProductTube.reflected_character
