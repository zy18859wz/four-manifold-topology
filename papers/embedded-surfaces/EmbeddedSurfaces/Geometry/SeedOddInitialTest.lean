import EmbeddedSurfaces.Geometry.SeedOddSeamOrder
import EmbeddedSurfaces.Geometry.SeedEvenFirstPrimitive
import EmbeddedSurfaces.Algebra.FreeBoundary

/-! A two-bank test in the odd physical page detecting the first vertical meridian. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.OddInitialTest
open ProductMarking PageBoundary PolygonTransport HorizontalBank RimIncidence
variable (r : ℕ)
local notation "g" => 2*r+1
local notation "w" => (SeamLongitudes.main g (by omega))⁻¹

theorem root_free : FreeBoundary.RootFree w := by
  intro x n eqn
  let χ:=OddSeamOrder.character r
  have h := ((map_zpow χ x n).symm.trans (congrArg χ eqn)).trans (OddSeamOrder.signed_values r).1
  have val : n*(χ x).toAdd= -1 := by simpa using congrArg Multiplicative.toAdd h
  exact Int.eq_one_or_neg_one_of_mul_eq_one (show n*(-(χ x).toAdd)=1 by rw [mul_neg,val]; decide)

def probe (hr : 0<r) : Loops (Page g) (south g) :=
  EvenFirstWord.pageLetter (⟨0,by omega⟩ : Fin g) false *
    (EvenFirstWord.pageLetter (⟨1,by omega⟩ : Fin g) false)⁻¹

private theorem bank (i : Fin g) : OddSeamOrder.character r (EvenFirstWord.pageLetter i false)=.ofAdd 1 := by
  rw [EvenFirstWord.bank_value,ite_eq_right Bool.false_ne_true]
  change FreeGroup.lift _ ((BankBasis.equivalence g).symm ((castGroup _).symm ((castGroup _) _)))=_
  rw [MulEquiv.symm_apply_apply,← BankBasis.equivalence_of g i,MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]

theorem probe_out (hr : 0<r) : probe r hr∉Subgroup.zpowers w := by
  let i : Fin g := ⟨0,by omega⟩
  let j : Fin g := ⟨1,by omega⟩
  have ne : j≠i := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  rintro ⟨n,h⟩
  change w^n=probe r hr at h
  let χ := OddSeamOrder.character r
  have eval : χ (probe r hr)=1 := by rw [probe,map_mul,map_inv,bank,bank,mul_inv_cancel]
  have e := (map_zpow χ w n).symm.trans ((congrArg χ h).trans eval)
  change (OddSeamOrder.character r w)^n=1 at e
  rw [(OddSeamOrder.signed_values r).1] at e
  have unit : n=0 := by simpa using congrArg Multiplicative.toAdd e
  rw [unit,zpow_zero] at h
  have z := congrArg (EvenFirstPrimitive.pageCoordinate i) h
  change EvenFirstPrimitive.pageCoordinate i 1=EvenFirstPrimitive.pageCoordinate i
    (EvenFirstWord.pageLetter i false*(EvenFirstWord.pageLetter j false)⁻¹) at z
  simp only [map_one,map_mul,map_inv,EvenFirstPrimitive.bank_value,ite_eq_left rfl,ne,ite_false,inv_one,mul_one] at z
  contradiction

theorem intersection (x : Loops (Page g) (PageBoundary.south g)) (outside : x∉Subgroup.zpowers w) :
    Subgroup.zpowers w ⊓ (Subgroup.zpowers w).map (MulAut.conj x).toMonoidHom=⊥ := by
  let B := (castGroup (rootSouth g)).symm.trans (BankBasis.equivalence g).symm
  have free : FreeBoundary.RootFree (B w) := by
    intro y n eqn
    apply root_free r (B.symm y) n
    apply B.injective
    rw [map_zpow,MulEquiv.apply_symm_apply,eqn]
  apply le_antisymm _ bot_le
  rintro z ⟨⟨n,hn⟩,y,⟨k,rfl⟩,eqn⟩
  change z=1
  by_contra ne
  have h₁ : B z∈Subgroup.zpowers (B w) := ⟨n,((map_zpow B w n).symm.trans (congrArg B hn))⟩
  have h₂ : B z∈(Subgroup.zpowers (B w)).map (MulAut.conj (B x)) := by
    refine ⟨(B w)^k,⟨k,rfl⟩,?_⟩
    change x*w^k*x⁻¹=z at eqn
    change B x*(B w)^k*(B x)⁻¹=B z
    simpa only [map_mul,map_inv,map_zpow] using congrArg B eqn
  have found := FreeBoundary.malnormal_zpowers free (B x) (B z) h₁ (fun e => ne (B.injective (e.trans B.map_one.symm))) h₂
  obtain ⟨j,hj⟩ := found
  exact outside ⟨j,B.injective ((map_zpow B w j).trans hj)⟩

open scoped commutatorElement
private abbrev perm := Equiv.Perm (Fin 3)
private def letters (i : Fin (2*r+1)) : perm := if i.val=0 then Equiv.swap 0 1 else
  if i.val=1 then Equiv.swap 1 2 else 1

private theorem detects (n : ℕ) (h : 2*n≤g) :
    SeamLongitudes.handles (letters r) n h =
      if n=0 then 1 else ⁅(Equiv.swap 0 1 : perm),(Equiv.swap 1 2 : perm)⁻¹⁆ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [SeamLongitudes.handles,letters]
    | succ n =>
      change SeamLongitudes.handles _ (n+1) _ * ⁅_,_⁻¹⁆ = _
      rw [ih]
      simp [letters,show ¬2*(n+1)=0 by omega, show ¬2*(n+1)=1 by omega,
        show ¬2*(n+1)+1=0 by omega,show ¬2*(n+1)+1=1 by omega]

/-- The two actual boundary subgroups of the positive-genus, two-boundary page
meet trivially, with the exceptional loop based using the chosen disk arc. -/
theorem boundaries (hr : 0<r) :
    Subgroup.zpowers (SeamLongitudes.exceptional r) ⊓ Subgroup.zpowers w=⊥ := by
  let B := (castGroup (rootSouth g)).symm.trans (BankBasis.equivalence g).symm
  let F := (FreeGroup.lift (letters r)).comp B.toMonoidHom
  have ev (i) : F (castGroup (rootSouth g) (generator i))=letters r i := by
    change FreeGroup.lift _ ((BankBasis.equivalence g).symm ((castGroup _).symm ((castGroup _) _)))=_
    rw [MulEquiv.symm_apply_apply,←BankBasis.equivalence_of g i,MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]
  obtain ⟨a,b⟩ := SeamLongitudes.odd_eval r F (letters r) ev
  have last : letters r (PageGaps.lastDisk r)=1 := by
    simp [letters,PageGaps.lastDisk,show 2*r≠0 by omega,show 2*r≠1 by omega]
  rw [detects,ite_eq_right hr.ne',last,mul_one] at a
  rw [last] at b
  have ne : (SeamLongitudes.exceptional r)≠w⁻¹ := by
    intro h
    have t := congrArg F h
    rw [map_inv,a,b,inv_inv] at t
    exact (by decide : (1:perm) 0 ≠ ⁅(Equiv.swap 0 1 : perm),(Equiv.swap 1 2 : perm)⁻¹⁆ (0:Fin 3))
      (congrArg (fun z : perm => z 0) t)
  apply le_antisymm _ bot_le
  rintro z ⟨⟨u,hu⟩,v,hv⟩
  change z=1
  change (SeamLongitudes.exceptional r)^u=z at hu
  change w^v=z at hv
  have eqn := hu.trans hv.symm
  let χ := OddSeamOrder.character r
  have mag := congrArg χ eqn
  dsimp only [χ] at mag
  rw [map_zpow,map_zpow,(OddSeamOrder.signed_values r).1,(OddSeamOrder.signed_values r).2] at mag
  have sign : u= -v := by simpa using congrArg Multiplicative.toAdd mag
  by_contra nz
  have nu : u≠0 := by rintro rfl; rw [zpow_zero] at hu; exact nz hu.symm
  apply ne
  apply B.injective
  apply (zpow_left_injective nu : Function.Injective (fun x : FreeGroup (Fin g) => x^u))
  change (B _)^u=(B _)^u
  rw [←map_zpow,←map_zpow]
  apply congrArg B
  rw [inv_zpow,← zpow_neg,sign,neg_neg]
  simpa only [sign] using eqn

end EmbeddedSurfaces.Geometry.Seed.OddInitialTest
#print axioms EmbeddedSurfaces.Geometry.Seed.OddInitialTest.root_free
#print axioms EmbeddedSurfaces.Geometry.Seed.OddInitialTest.probe_out
#print axioms EmbeddedSurfaces.Geometry.Seed.OddInitialTest.intersection
#print axioms EmbeddedSurfaces.Geometry.Seed.OddInitialTest.boundaries
