import EmbeddedSurfaces.Paper.OneSurgeryAlexander
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Prod

/-! The group calculation in Corollary 15.2, iterated along actual group pushouts. -/

noncomputable section
namespace EmbeddedSurfaces.Paper
open Alexander
universe u
local notation "Λ" => LaurentPolynomial ℤ

/-- Start with the indicated marked group. Each new index is forced to be the
concrete disk or rim pushout. The module index lists all summands in surgery order. -/
inductive SurgerySequence : (G : Type u) → [Group G] → Marking G → ModuleCat.{u} Λ → Type (u+1)
  | start {G : Type u} [Group G] (a : Marking G) :
      SurgerySequence G a (ModuleCat.of Λ (Carrier a))
  | disk {G K : Type u} [Group G] [Group K] {a : Marking G} {V : ModuleCat.{u} Λ}
      (seq : SurgerySequence G a V) (b : Marking K) :
      SurgerySequence (Disk.Pushout a b) (Disk.marking a b) (ModuleCat.of Λ (V × Carrier b))
  | rim {G K : Type u} [Group G] [Group K] {a : Marking G} {V : ModuleCat.{u} Λ}
      (seq : SurgerySequence G a V) (b : Marking K) (h : G) (hc : Commute a.meridian h)
      (hz : a.character h = 1) :
      SurgerySequence (Rim.Pushout a b h hc) (Rim.marking a b h hc) (ModuleCat.of Λ (V × Carrier b))

/-- The module of any finite mixed sequence splits into its seed and knot summands. -/
def SurgerySequence.totalAlexander {G : Type u} [Group G] {a : Marking G} {V : ModuleCat.{u} Λ}
    (seq : SurgerySequence G a V) : Carrier a ≃ₗ[Λ] V := by
  induction seq with
  | start => exact LinearEquiv.refl _ _
  | disk _ b ih => exact (diskAlexander _ b).trans (ih.prodCongr (LinearEquiv.refl _ _))
  | rim _ b h hc hz ih =>
    exact (rimAlexander _ b h hc hz).trans (ih.prodCongr (LinearEquiv.refl _ _))

/-- A faithful character has trivial Alexander module, in particular the
identity character of the initial infinite cyclic group. -/
theorem seedModule_subsingleton {G : Type u} [Group G] (a : Marking G)
    (hi : Function.Injective a.character) : Subsingleton (Carrier a) := by
  have hk : Subsingleton a.character.ker := ⟨fun x y => Subtype.ext (hi (x.2.trans y.2.symm))⟩
  constructor
  intro x y
  obtain ⟨g, rfl⟩ := ofKernel_surjective a x
  obtain ⟨h, rfl⟩ := ofKernel_surjective a y
  exact congrArg _ (hk.elim g h)
end EmbeddedSurfaces.Paper
