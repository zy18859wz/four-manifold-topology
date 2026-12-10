import EmbeddedSurfaces.Topology.TwoOpen
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Two simply connected open sets with two path components in their intersection. -/
noncomputable section
namespace EmbeddedSurfaces.DoubleOverlap
open OAI.AlgebraicTopology.VanKampen
variable {X : Type*} [TopologicalSpace X] (P : StarCover Unit Bool X)
  [SimplyConnectedSpace P.U] [SimplyConnectedSpace (P.V ())]

abbrev Z := Multiplicative ℤ

private def value (j : Bool) : Z := if j = P.preferred then 1 else Multiplicative.ofAdd 1

private theorem compatible : P.Compatible (1 : P.CenterGroup →* Z) (fun _ => 1) (fun _ j => value P j) := by
  constructor
  · simp [value]
  · intro i j p
    simp

/-- The signed traversal crosses the nonpreferred overlap and returns along the preferred one. -/
def winding : Loops X P.basepoint →* Z := (P.mapping (compatible P)).choose

theorem winding_stable (j : Bool) : winding P (P.stableLetter () j) = value P j :=
  (P.mapping (compatible P)).choose_spec.1.2.2 () j

def generator := P.stableLetter () (!P.preferred)

@[simp] theorem winding_generator : winding P (generator P) = Multiplicative.ofAdd 1 := by
  rw [generator,winding_stable,value]; cases P.preferred <;> rfl

/-- All loops are powers of the one oriented crossing, even if neither
component of the overlap is simply connected. -/
def equivalence : Loops X P.basepoint ≃* Z := by
  let inv := zpowersHom _ (generator P)
  have left : inv.comp (winding P) = MonoidHom.id _ := by
    apply P.unique_lift
    · ext x; rw [Subsingleton.elim x 1]; simp
    · rintro ⟨⟩; ext x; rw [Subsingleton.elim x 1]; simp
    · rintro ⟨⟩ j
      by_cases hj : j = P.preferred
      · subst j; simp
      · have he : j = !P.preferred := by revert hj; cases j <;> cases P.preferred <;> simp
        subst j
        change inv (winding P (generator P)) = generator P
        rw [winding_generator]; exact zpow_one _
  refine { winding P with invFun := inv, left_inv := DFunLike.congr_fun left, right_inv := ?_ }
  intro z
  change winding P (generator P ^ z.toAdd) = z
  rw [map_zpow,winding_generator]
  exact (MonoidHom.apply_mint Z (MonoidHom.id Z) z).symm

end EmbeddedSurfaces.DoubleOverlap
