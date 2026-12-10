import EmbeddedSurfaces.Geometry.SeedSeamLongitudes

/-! A single integral character detects both signed odd page boundaries.
The opposite signs agree with the two orientations used in the page word. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Function OAI.AlgebraicTopology.VanKampen
open scoped commutatorElement
namespace EmbeddedSurfaces.Geometry.Seed.OddSeamOrder
open ProductMarking PolygonTransport HorizontalBank RimIncidence SeamLongitudes
variable (r : ℕ)
local notation "g₀" => 2*r+1
private theorem abelian_handles {B : Type*} [CommGroup B] {g : ℕ} (v : Fin g → B) (n : ℕ) (h : 2*n≤g) :
    handles v n h=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change handles v n _ * ⁅_,_⁆=1
    rw [ih,one_mul]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all ..)

def character : Loops (Page g₀) (PageBoundary.south g₀) →* Zc :=
  (FreeGroup.lift (fun _ : Fin g₀ => Multiplicative.ofAdd (1:ℤ))).comp
    (((castGroup (rootSouth g₀)).symm.trans (BankBasis.equivalence g₀).symm).toMonoidHom)

theorem signed_values :
    character r (main g₀ (by omega))⁻¹=.ofAdd (-1) ∧ character r (exceptional r)=.ofAdd 1 := by
  let v := fun _ : Fin g₀ => Multiplicative.ofAdd (1:ℤ)
  have values (i : Fin g₀) : character r (castGroup (rootSouth g₀) (generator i))=v i := by
    change FreeGroup.lift _ ((BankBasis.equivalence g₀).symm ((castGroup _).symm ((castGroup _) _)))=_
    rw [MulEquiv.symm_apply_apply,←BankBasis.equivalence_of g₀ i,MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]
  obtain ⟨a,b⟩ := odd_eval r (character r) v values
  rw [abelian_handles,one_mul] at a
  exact ⟨a,b⟩

private theorem detects {A : Type*} [Group A] (f : A →* Zc) {x : A}
    (ne : f x ≠ 1) : ¬IsOfFinOrder x := by
  intro hx
  obtain ⟨n,hn,eq⟩ := hx.exists_pow_eq_one
  apply not_isOfFinOrder_of_isMulTorsionFree ne
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨n,hn, (map_pow f x n).symm.trans ((congrArg f eq).trans (map_one f))⟩

theorem infinite_main : ¬IsOfFinOrder (main g₀ (by omega))⁻¹ := by
  apply detects (character r)
  rw [(signed_values r).1]
  decide

theorem infinite_other : ¬IsOfFinOrder (exceptional r) := by
  apply detects (character r)
  rw [(signed_values r).2]
  decide
end EmbeddedSurfaces.Geometry.Seed.OddSeamOrder
#print axioms EmbeddedSurfaces.Geometry.Seed.OddSeamOrder.signed_values
#print axioms EmbeddedSurfaces.Geometry.Seed.OddSeamOrder.infinite_main
#print axioms EmbeddedSurfaces.Geometry.Seed.OddSeamOrder.infinite_other
