module

public import Brunnian.Essential.Hall
public import Brunnian.Geometry.Excision
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Markings in a free product

The two maps supplied by van Kampen carry the specified generator and
the specified complementary basis to a basis of the sum. The statement
keeps track of the labels and a distinguished letter.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function

variable {ι A B G : Type} [Group A] [Group B] [Group G]

theorem card_rest [Finite ι] (i : ι) : Nat.card {j // j ≠ i} + 1 = Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = i), Fintype.card_subtype_eq]
  omega

theorem trivial_basis [IsEmpty ι] (h : Subsingleton G) : Nonempty (FreeGroup ι ≃* G) := by
  have hfree : MonoidHom.id (FreeGroup ι) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    exact isEmptyElim i
  exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1
           map_mul' := fun _ _ => (one_mul 1).symm
           left_inv := fun x => (DFunLike.congr_fun hfree x).symm
           right_inv := fun _ => h.elim _ _ }⟩

/-- A distinguished cyclic free factor and an indexed free factor. -/
theorem free_sum {a : A →* G} {b : B →* G}
    (P : PiPushout (1 : Unit →* A) (1 : Unit →* B) a b)
    (i : ι) (e : Zed ≃* A) (d : FreeGroup {j // j ≠ i} ≃* B) :
    ∃ c : FreeGroup ι ≃* G, c (FreeGroup.of i) = a (e zGen) ∧
      ∀ j : {j // j ≠ i}, c (FreeGroup.of j.val) = b (d (FreeGroup.of j)) := by
  classical
  let f := FreeGroup.lift fun j =>
    if h : j = i then a (e zGen) else b (d (FreeGroup.of ⟨j,h⟩))
  let z : Zed →* FreeGroup ι := {
    toFun := fun n => FreeGroup.of i ^ n.toAdd
    map_mul' := fun m n => zpow_add _ m.toAdd n.toAdd
    map_one' := zpow_zero _ }
  let r := FreeGroup.lift (fun j : {j // j ≠ i} => FreeGroup.of j.val)
  obtain ⟨g,hga,hgb⟩ := P.lift (z.comp e.symm.toMonoidHom) (r.comp d.symm.toMonoidHom)
    (fun _ => by simp)
  have hfi : f (FreeGroup.of i) = a (e zGen) := by simp [f]
  have hfj (j : {j // j ≠ i}) : f (FreeGroup.of j.val) = b (d (FreeGroup.of j)) := by
    simp [f, j.property]
  have hgi : g (a (e zGen)) = FreeGroup.of i := by simp [hga, z, zGen]
  have hgj (j : {j // j ≠ i}) : g (b (d (FreeGroup.of j))) = FreeGroup.of j.val := by
    simp [hgb, r]
  have hl : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    by_cases hj : j = i
    · subst j
      exact (congrArg g hfi).trans hgi
    · exact (congrArg g (hfj ⟨j,hj⟩)).trans (hgj ⟨j,hj⟩)
  have hr : f.comp g = MonoidHom.id _ := by
    apply P.unique
    · have ha : (f.comp g).comp a = a := cyclic_ext e ((congrArg f hgi).trans hfi)
      exact fun x => DFunLike.congr_fun ha x
    · have hb : ((f.comp g).comp b).comp d.toMonoidHom = b.comp d.toMonoidHom := by
        apply FreeGroup.ext_hom
        exact fun j => (congrArg f (hgj j)).trans (hfj j)
      intro x
      obtain ⟨y, rfl⟩ := d.surjective x
      exact DFunLike.congr_fun hb y
  exact ⟨{ toFun := f, invFun := g, map_mul' := map_mul _
           left_inv := fun x => DFunLike.congr_fun hl x
           right_inv := fun y => DFunLike.congr_fun hr y }, hfi, hfj⟩

end Brunnian.Basis
