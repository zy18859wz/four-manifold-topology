import EmbeddedSurfaces.Geometry.SeedEvenFirstCircuit

/-! A signed integral character detecting the first even geometric circuit.
The two horizontal copies fold onto the same physical page; one free
coordinate counts the first bank traversed by its upper chord. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.EvenFirstPrimitive
open RimIncidence ProductMarking PageBoundary PageCover EvenVertical EvenFirstWord Amalgam
variable {g : ℕ}

private def pageBasis (g : ℕ) : FreeGroup (Fin g) ≃* Loops (Page g) (south g) :=
  (BankBasis.equivalence g).trans (HorizontalBank.castGroup (HorizontalBank.rootSouth g))

private theorem pageBasis_of (i : Fin g) :
    pageBasis g (FreeGroup.of i)=HorizontalBank.castGroup (HorizontalBank.rootSouth g) (PolygonTransport.generator i) := by
  simp only [pageBasis,MulEquiv.trans_apply,BankBasis.equivalence_of]

/-- Signed exponent of one specified bank in the geometric page basis. -/
def pageCoordinate (i : Fin g) : Loops (Page g) (south g) →* Zc :=
  (FreeGroup.lift (fun j : Fin g => if j=i then (.ofAdd 1 : Zc) else 1)).comp
    (pageBasis g).symm.toMonoidHom

theorem bank_value (i j : Fin g) (b : Bool) :
    pageCoordinate i (pageLetter j b) =
      if j=i then (if b then .ofAdd (-1) else .ofAdd 1) else 1 := by
  rw [EvenFirstWord.bank_value,← pageBasis_of]
  have value : pageCoordinate i (pageBasis g (FreeGroup.of j)) =
      (if j=i then (.ofAdd 1 : Zc) else 1) := by
    simp only [pageCoordinate,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_inv, value]
  split <;> rfl

variable (r : ℕ) (hr : 0<r)
local notation "C₀" => (peripheral (evenRegions r hr) ()).range
local notation "pt" => Horizontal.upper (2*r) (south (2*r))

def fold : Loops (surface (2*r)) pt →* Loops (Page (2*r)) (south (2*r)) :=
  (lift (C₀).subtype (C₀).subtype (MonoidHom.id _) (MonoidHom.id _) rfl).comp (basedDouble r hr).toMonoidHom

theorem fold_mixed (x y : Loops (Page (2*r)) (south (2*r))) :
    fold r hr (mixed x y)=x*y := by
  change lift (C₀).subtype (C₀).subtype (MonoidHom.id _) (MonoidHom.id _) rfl (basedDouble r hr (mixed x y))=_
  rw [in_double,map_mul,lift_left,lift_right]
  rfl

/-- The character on the fundamental group of the actual closed surface. -/
def character (i : Fin (2*r)) : Loops (surface (2*r)) pt →* Zc :=
  (pageCoordinate i).comp (fold r hr)

/-- Count the first bank. The negative traversal on the other page is on a
different bank, for any physical access endpoints. -/
theorem circuit_positive (a b : unitInterval) (i j : Fin (2*r)) (h : i≠j) :
    character r hr i (toLoop (.mk (EvenFirstCircuit.circuit a b i j)))=.ofAdd 1 := by
  rw [EvenFirstCircuit.circuit_word]
  change pageCoordinate i (fold r hr _) = _
  rw [fold_mixed,map_mul,bank_value,bank_value]
  simp [Ne.symm h]

theorem candidate_positive :
    character r hr ⟨0,by omega⟩ (candidate r hr)=.ofAdd 1 := by
  let i : Fin (2*r) := ⟨0,by omega⟩
  let j : Fin (2*r) := ⟨1,by omega⟩
  change pageCoordinate i (fold r hr (mixed (pageLetter i false) (pageLetter j true)))=_
  rw [fold_mixed,map_mul,bank_value,bank_value]
  have h : j≠i := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  simp [h]

/-- The circuit generates a split infinite cyclic summand of the geometric
group's abelianization. The displayed section sends +1 to its class. -/
theorem split_abelian (a b : unitInterval) (i j : Fin (2*r)) (h : i≠j) :
    let w := toLoop (.mk (EvenFirstCircuit.circuit a b i j))
    let κ := Group.Abelianization.lift (character r hr i)
    ∃ sec : Zc →* Group.Abelianization (Loops (surface (2*r)) pt),
      sec (.ofAdd 1)=Group.Abelianization.of w ∧ κ.comp sec=MonoidHom.id _ := by
  let w := toLoop (.mk (EvenFirstCircuit.circuit a b i j))
  let sec := zpowersHom (Group.Abelianization (Loops (surface (2*r)) pt)) (Group.Abelianization.of w)
  have ep := circuit_positive r hr a b i j h
  refine ⟨sec, ?_, MonoidHom.ext fun n => ?_⟩
  · change Group.Abelianization.of w ^ (1 : ℤ) = _
    exact zpow_one _
  change Group.Abelianization.lift (character r hr i) ((Group.Abelianization.of w)^n.toAdd)=n
  rw [map_zpow,Group.Abelianization.lift_apply_of,show character r hr i w=.ofAdd 1 from ep]
  exact (MonoidHom.apply_mint _ (MonoidHom.id Zc) n).symm

end EmbeddedSurfaces.Geometry.Seed.EvenFirstPrimitive
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstPrimitive.circuit_positive
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstPrimitive.candidate_positive
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstPrimitive.split_abelian
