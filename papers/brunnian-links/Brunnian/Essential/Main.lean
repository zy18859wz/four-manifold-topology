module

public import Brunnian.Basis.Surgery
public import Brunnian.Partner.Main
public import Brunnian.Essential.Reduction
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The essential embedding characterization

The three large arguments are independent. The first uses Hall, covers and
basis surgery, the second a marked partner and an exhaustion, and the third
only a collar and product embeddings. No two-knot input occurs here.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function

structure EssentialInputs : Prop where
  lift : LiftInputs
  basis : BasisInputs
  regroup : RegroupingInputs

/-- The first implication, with the last-handle computation supplied by
the simultaneous surgery argument of Lemma 2.2. -/
theorem intoHandle_of_intoJ (L : LiftInputs) (B : BasisInputs) {A : Four}
    (compact : A.Compact) (bd : BoundaryIso A) (h : IntoJ A) : IntoHandle A :=
  intoHandle_of_basis L (lastBasisSurgery B) compact bd h

/-- Theorem 2.1. The diffeomorphism in (iii) is entirely unmarked. -/
theorem theorem_2_1 (P : EssentialInputs) {A : Four}
    (compact : A.Compact) (bd : BoundaryIso A) :
    (IntoJ A ↔ IntoHandle A) ∧
    (IntoHandle A ↔ Diffeomorphic (int4 A.pts) cylinder) := by
  have a := intoHandle_of_intoJ P.lift P.basis compact bd
  have b := standardInterior_of_intoHandle P.regroup compact bd
  have c := intoJ_of_standardInterior P.lift.product bd
  exact ⟨⟨a,c ∘ b⟩,⟨b,a ∘ c⟩⟩

theorem noEssential_of_nonstandard (P : EssentialInputs) {A : Four}
    (compact : A.Compact) (bd : BoundaryIso A) (h : ¬ Diffeomorphic (int4 A.pts) cylinder) :
    NoEssentialJ A := by
  obtain ⟨a,b⟩ := theorem_2_1 P compact bd
  exact fun t => h (b.mp (a.mp t))

/-- A nonzero map from an infinite cyclic group to a free group is injective.
Here the torsion-free theorem is Mathlib's, with no finiteness requirement. -/
theorem cyclic_injective_free {ι G H : Type} [Group G] [Group H] (a : G →* H)
    (e : Zed ≃* G) (b : FreeGroup ι ≃* H) (ha : a (e zGen) ≠ 1) : Injective a := by
  have hn : b.symm (a (e zGen)) ≠ 1 :=
    fun h => ha (b.symm.injective (h.trans (map_one b.symm).symm))
  intro x y
  obtain ⟨m,rfl⟩ := cyclic_generated e x
  obtain ⟨n,rfl⟩ := cyclic_generated e y
  intro h
  have eq := congrArg b.symm h
  rw [map_zpow,map_zpow,map_zpow,map_zpow] at eq
  exact congrArg (fun k : ℤ => e zGen ^ k) (IsMulTorsionFree.zpow_right_injective hn eq)

theorem Emb.Essential.injective_in_J (group : StandardFree) (p : ProductInputs)
    {A J : Four} {m : ℕ} (bd : BoundaryIso A) (hJ : IsJ m J)
    {a : Emb A J} (h : a.Essential) : Injective a.π := by
  obtain ⟨e⟩ := bd.cyclic p
  obtain ⟨b⟩ := group hJ
  exact cyclic_injective_free a.π e b (h.generator e)

end Brunnian
