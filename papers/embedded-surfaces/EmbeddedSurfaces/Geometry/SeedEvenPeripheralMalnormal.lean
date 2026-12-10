import EmbeddedSurfaces.Geometry.SeedEvenPeripheral
import EmbeddedSurfaces.Algebra.FreeBoundary

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen commutatorElement
namespace EmbeddedSurfaces.Geometry.Seed.EvenPeripheralMalnormal
open PageBoundary ProductMarking BoundaryCircles RimIncidence HorizontalBank PolygonTransport
variable (r : ℕ) (hr : 0<r)
local notation "g" => 2*r
local notation "w" => SeamLongitudes.main g (by omega)
private abbrev detector := FreeGroup Bool
private def letters (i : Fin (2*r)) : detector := if i.val=0 then FreeGroup.of true else
  if i.val=1 then (FreeGroup.of false)⁻¹ else 1

private theorem detects (n : ℕ) (h : 2*n≤g) :
    SeamLongitudes.handles (letters r) n h =
      if n=0 then 1 else ⁅(FreeGroup.of true),(FreeGroup.of false)⁆ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [SeamLongitudes.handles,letters]
    | succ n =>
      change SeamLongitudes.handles _ (n+1) _ * ⁅_,_⁻¹⁆ = _
      rw [ih]
      simp [letters,show ¬2*(n+1)=0 by omega, show ¬2*(n+1)=1 by omega,
        show ¬2*(n+1)+1=1 by omega]

theorem root_free : FreeBoundary.RootFree w := by
  let B := (castGroup (rootSouth g)).symm.trans (BankBasis.equivalence g).symm
  let F := (FreeGroup.lift (letters r)).comp B.toMonoidHom
  have ev : ∀ i, F (castGroup (rootSouth g) (generator i))=letters r i := by
    intro i
    change FreeGroup.lift _ ((BankBasis.equivalence g).symm ((castGroup _).symm ((castGroup _) _)))=_
    rw [MulEquiv.symm_apply_apply,←BankBasis.equivalence_of g i,MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]
  have m := SeamLongitudes.even_eval r hr F (letters r) ev
  rw [detects,if_neg hr.ne'] at m
  have test : FreeBoundary.RootFree ⁅FreeGroup.of true,FreeGroup.of false⁆ := by
    apply FreeBoundary.rootFree_of_count_one (letter := (true,true))
    · refine ⟨FreeGroup.isReduced_toWord,?_⟩
      intro a ha b hb
      change a ∈ some (false,false) at ha
      change b ∈ some (true,true) at hb
      rw [Option.mem_some_iff] at ha hb
      subst a; subst b; decide
    · decide
  intro x n eqn
  exact test (F x) n (((map_zpow F x n).symm.trans (congrArg F eqn)).trans m)

/-- The based perimeter subgroup of the physical polynomial page is malnormal. -/
theorem intersection (x : Loops (Page g) (PageBoundary.south g)) (outside : x∉Subgroup.zpowers w) :
    Subgroup.zpowers w ⊓ (Subgroup.zpowers w).map (MulAut.conj x).toMonoidHom=⊥ := by
  let B := (castGroup (rootSouth g)).symm.trans (BankBasis.equivalence g).symm
  have free : FreeBoundary.RootFree (B w) := by
    intro y n eqn
    apply root_free r hr (B.symm y) n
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

end EmbeddedSurfaces.Geometry.Seed.EvenPeripheralMalnormal
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenPeripheralMalnormal.root_free
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenPeripheralMalnormal.intersection
