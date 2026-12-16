module

public import Brunnian.Geometry.Fundamental
public import Mathlib.Topology.Covering.Basic
public import Mathlib.GroupTheory.Index

/-! # Smooth coverings with based fundamental groups -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

/-- Local diffeomorphism in the relative topologies, including at the boundary. -/
def LocalDiffOn (f : V → V) (X Y : Region) : Prop :=
  ∀ x ∈ X, ∃ U W : Region, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ IsDiff f (X ∩ U) (Y ∩ W)

/-- Connected smooth covering from X to Y. Its action on fundamental groups
is recorded using a choice of basing. -/
structure Cover (X Y : Four) where
  f : V → V
  π : X.π →* Y.π
  induced : Induces X Y f π
  maps : MapsTo f X.pts Y.pts
  onto : SurjOn f X.pts Y.pts
  cover : IsCoveringMap (maps.restrict f X.pts Y.pts)
  localDiff : LocalDiffOn f X.pts Y.pts

namespace Cover
variable {X Y : Four} (p : Cover X Y)

def Fiber (y : Y.pts) := {x : X.pts // p.f x.val = y.val}

def Degree (d : ℕ) : Prop :=
  ∀ y : Y.pts, Finite (p.Fiber y) ∧ Nat.card (p.Fiber y) = d

def FinitelySheeted : Prop := ∃ d : ℕ, p.Degree d

theorem degree_pos {d : ℕ} (hd : p.Degree d) : 0 < d := by
  obtain ⟨x, hx, he⟩ := p.onto Y.base.property
  let : Nonempty (p.Fiber Y.base) := ⟨⟨⟨x, hx⟩, he⟩⟩
  let : Finite (p.Fiber Y.base) := (hd Y.base).1
  rw [← (hd Y.base).2]
  exact Nat.card_pos

end Cover
end Brunnian
