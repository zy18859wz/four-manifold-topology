import IXClassification
import IXBankExtension

/-! Intrinsic compact bordered surfaces. The normal forms and the extension
of one boundary map are stated uniformly for any positive boundary count. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Seed ProductMarking Rim Rim.History ArcMarked
variable {X : Type} [TopologicalSpace X]

structure Ordinary (D : Set X) : Prop where
  compact : CompactSpace X
  hausdorff : T2Space X
  connected : PathConnectedSpace X
  plane : ∀ x : ↥Dᶜ, ∃ c : OpenPartialHomeomorph X (Euclid 2), x.val∈c.source
  half : ∀ x : D, ∃ c : OpenPartialHomeomorph X (Euclid 1 × CutSurface.Ray),
    x.val∈c.source ∧ (c x.val).2.val=0
  orientable : CoherentOrientation.Orientable 2 ↥Dᶜ

theorem Surface.ordinary {p : Bool→C(Circle,X)} (h : Surface p) : Ordinary (edge p) where
  compact := h.compact
  hausdorff := h.hausdorff
  connected := h.connected
  plane := h.plane
  half x := by
    rcases x with ⟨x,⟨z,rfl⟩|⟨z,rfl⟩⟩
    · exact h.half false z
    · exact h.half true z
  orientable := h.orientable

/-- A parametrization labels all boundary components. The circle parameter
is disregarded by the homeomorphism classification. -/
def circles {n : ℕ} {D : Set X} (e : Fin n × Circle ≃ₜ D) (i : Fin n) : C(Circle,X) :=
  ⟨fun z=>(e (i,z)).val, continuous_subtype_val.comp (e.continuous.comp (continuous_const.prodMk continuous_id))⟩

structure Models where
  space : ℕ → ℕ → TopCat.{0}
  circles : ∀ b g, Fin b → C(Circle,space b g)

def Models.classifies (M : Models) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (D : Set X), Ordinary D →
    ∀ (b : ℕ), 0<b → ∀ p : Fin b × Circle ≃ₜ D,
    ∃ (g : ℕ) (e : X ≃ₜ M.space b g), ∀ i : Fin b,e '' range (Bordered.circles p i)=range (M.circles b g i)

def Models.fundamentalGroups (M : Models) : Prop :=
  ∀ b, 0<b → ∀ g,∀ x : M.space b g,
    Nonempty (Loops (M.space b g) x ≃* FreeGroup (Fin (2*g+b-1)))

/-- Standard list of orientable compact surfaces with positive boundary count,
with boundary matching and the classical rank of their fundamental groups. -/
def NormalForms : Prop := ∃ M : Models, M.classifies ∧ M.fundamentalGroups

/-- Extend any one boundary-circle homeomorphism and preserve all the
other components setwise. No values on those components are prescribed. -/
def BoundaryTheorem : Prop := ∀ (X : Type) [TopologicalSpace X] (D : Set X), Ordinary D →
    ∀ (n : ℕ) (p : Fin n × Circle ≃ₜ D) (i : Fin n) (u : Circle≃ₜCircle),
    ∃ e : X≃ₜX,(∀ z,e (circles p i z)=circles p i (u z)) ∧ ∀ k,e '' range (circles p k)=range (circles p k)

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.Surface.ordinary
