import IXBordered

/-! Identify the physical cut and polygon by the classification of arbitrary
compact orientable bordered surfaces, and the rank of the standard models. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Seed Rim Rim.History ArcMarked ProductMarking PageBoundary SurfaceBanks

structure TwoBoundaryModels where
  space : ℕ → TopCat.{0}
  circles : ∀ r, Bool → C(Circle,space r)

/-- The two-boundary case of classification with a prescribed correspondence
of boundary components as sets. No boundary or arc parametrizations are matched. -/
def Exhaustive (D : TwoBoundaryModels) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (p : Bool → C(Circle,X)), Surface p →
    ∃ (r : ℕ) (e : X≃ₜD.space r), ∀ b, e '' range (p b)=range (D.circles r b)

/-- Ordinary fundamental group of a genus-r surface with two boundary circles. -/
def StandardRank (D : TwoBoundaryModels) : Prop := ∀ r,∀ x : D.space r,
    Nonempty (Loops (D.space r) x ≃* FreeGroup (Fin (2*r+1)))

def Classification : Prop := ∃ D : TwoBoundaryModels, Exhaustive D ∧ StandardRank D

/-- Finite free ranks are distinguished by counting homomorphisms to a group of order two. -/
theorem rank_unique {m n : ℕ} (e : FreeGroup (Fin m) ≃* FreeGroup (Fin n)) : m=n := by
  let B:=Multiplicative (ZMod 2)
  let f : (Fin m → B) ≃ (Fin n → B) :=
    FreeGroup.lift.trans (e.monoidHomCongrLeftEquiv.trans FreeGroup.lift.symm)
  have sz:=Fintype.card_congr f
  have two : Fintype.card B=2 := ZMod.card 2
  rw [Fintype.card_fun,Fintype.card_fun,two,Fintype.card_fin,Fintype.card_fin] at sz
  exact (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp sz

open private pageBasis from EmbeddedSurfaces.Geometry.SeedEvenFirstPrimitive

theorem identify (C : Classification) {X : Type} [TopologicalSpace X]
    (p : Bool → C(Circle,X)) (surf : Surface p) (pages : ∀ r, Surface (model r)) :
    ∃ (r : ℕ) (e : X ≃ₜ Page (2*r+1)), ∀ b,
      range ((e.symm:C(_,_)).comp (model r b))=range (p b) := by
  obtain ⟨D,normal,ranks⟩:=C
  obtain ⟨r,e,he⟩:=normal X p surf
  obtain ⟨s,f,hf⟩:=normal _ _ (pages r)
  let x:=south (2*r+1)
  obtain ⟨v⟩:=ranks s (f x)
  have cmp:=(pageBasis (2*r+1)).trans ((RimIncidence.loopEquiv f.toHomotopyEquiv x).trans v)
  have eqn:=rank_unique cmp
  have esr : s=r := by omega
  subst s
  let E:=e.trans f.symm
  refine ⟨r,E,?_⟩
  intro b; ext y
  constructor
  · rintro ⟨z,rfl⟩
    have mem : f (model r b z)∈e '' range (p b) := (he b).symm ▸ ((hf b) ▸ mem_image_of_mem f (mem_range_self z))
    obtain ⟨_,⟨w,rfl⟩,h⟩:=mem
    exact ⟨w,e.eq_symm_apply.mpr h⟩
  · rintro ⟨w,rfl⟩
    have mem : e (p b w)∈f '' range (model r b) := (hf b).symm ▸ ((he b) ▸ mem_image_of_mem e (mem_range_self w))
    obtain ⟨_,⟨z,rfl⟩,h⟩:=mem
    exact ⟨z,e.symm_apply_eq.mpr h⟩
end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.rank_unique
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.identify
