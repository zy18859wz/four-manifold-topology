import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.RepresentationTheory.Basic

/-! Change of basepoint on the cubical homotopy groups of Mathlib. The boundary
of the whole cube travels along the specified path. -/
noncomputable section
namespace SurfaceConcordance
open scoped Topology

abbrev PiTwo (X : Type*) [TopologicalSpace X] (x : X) := Additive (HomotopyGroup.Pi 2 X x)
abbrev PiThree (X : Type*) [TopologicalSpace X] (x : X) := Additive (HomotopyGroup.Pi 3 X x)

variable {X : Type*} [TopologicalSpace X] {x y : X}

def movingBoundary {n : ℕ} (γ : Path x y) (a : GenLoop (Fin n) X x)
    (b : GenLoop (Fin n) X y) : Prop :=
  ∃ H : a.val.Homotopy b.val, ∀ t z, z ∈ Cube.boundary (Fin n) → H (t,z) = γ t

/-- Classical basepoint action, specified on all representatives by actual
homotopies with a moving, spatially constant boundary. Hatcher, §4.1. -/
axiom External.cubical_action (X : Type*) [TopologicalSpace X] (x : X) :
    ∃ R : Representation ℤ (FundamentalGroup X x) (PiTwo X x),
      ∀ (γ : Path x x) (a b : GenLoop (Fin 2) X x),
        R (FundamentalGroup.fromPath ⟦γ⟧) (Additive.ofMul ⟦a⟧) =
          Additive.ofMul ⟦b⟧ ↔ movingBoundary γ a b

def piTwoRep (X : Type*) [TopologicalSpace X] (x : X) :
    Representation ℤ (FundamentalGroup X x) (PiTwo X x) :=
  (External.cubical_action X x).choose

theorem piTwoRep_spec (γ : Path x x) (a b : GenLoop (Fin 2) X x) :
    piTwoRep X x (FundamentalGroup.fromPath ⟦γ⟧) (Additive.ofMul ⟦a⟧) =
      Additive.ofMul ⟦b⟧ ↔ movingBoundary γ a b :=
  (External.cubical_action X x).choose_spec γ a b

end SurfaceConcordance
