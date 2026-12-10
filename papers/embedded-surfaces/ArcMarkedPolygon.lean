import IntrinsicCutSite
import EmbeddedSurfaces.Geometry.SeedOddPeripheralMarks
import EmbeddedSurfaces.Geometry.SeedBankBasis

/-! A based peripheral basis on the concrete orientable polygon with two
boundary circles. The last disk gives c. Reversing every second switch gives
the conventional order and sign for the handle commutators. -/
noncomputable section
open Set Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen commutatorElement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.Seed.ArcMarkedPolygon
open FreeBoundary ProductMarking PolygonTransport HorizontalBank PageBoundary RimIncidence SurgerySpan

private def idx {r : ℕ} : Letter r → Fin (2*r+1)
  | .a i => ⟨2*i.val,by omega⟩
  | .b i => ⟨2*i.val+1,by omega⟩
  | .c => PageGaps.lastDisk r

private def decode (r : ℕ) (i : Fin (2*r+1)) : Letter r :=
  if h : i.val=2*r then .c
  else if i.val%2=0 then .a ⟨i.val/2,by omega⟩ else .b ⟨i.val/2,by omega⟩

private def letters (r : ℕ) : Fin (2*r+1) ≃ Letter r where
  toFun := decode r
  invFun := idx
  left_inv i := by
    apply Fin.ext
    simp only [decode]
    split
    · simpa [idx,PageGaps.lastDisk] using (‹i.val=2*r›).symm
    · split <;> dsimp [idx] <;> omega
  right_inv x := by
    cases x with
    | c => simp [idx,decode,PageGaps.lastDisk]
    | a i =>
      rw [idx,decode,dite_eq_right (by dsimp; omega),ite_eq_left (by dsimp; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    | b i =>
      rw [idx,decode,dite_eq_right (by dsimp; omega),ite_eq_right (by dsimp; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)

private def signed {r : ℕ} : Letter r → SurfaceFree r
  | .a i => FreeGroup.of (.a i)
  | .b i => (FreeGroup.of (.b i))⁻¹
  | .c => FreeGroup.of .c

private def signs (r : ℕ) : SurfaceFree r ≃* SurfaceFree r := by
  let f:=FreeGroup.lift (signed (r:=r))
  have eqn : f.comp f=MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    change f (f (FreeGroup.of x))=FreeGroup.of x
    cases x <;> simp [f,signed]
  exact {f with invFun:=f,left_inv:=DFunLike.congr_fun eqn,right_inv:=DFunLike.congr_fun eqn}

private def value (r : ℕ) (i : Fin (2*r+1)) := signed (letters r i)

private theorem value_idx {r : ℕ} (x : Letter r) : value r (idx x)=signed x :=
  congrArg signed ((letters r).apply_symm_apply x)

/-- Explicit coordinates on the genuine page fundamental group at the
south corner. Its last switch is based using the geometric spanning arc β. -/
def basis (r : ℕ) : Loops (Page (2*r+1)) (south _) ≃* SurfaceFree r :=
  (((castGroup (rootSouth _)).symm.trans (BankBasis.equivalence _).symm).trans
    (FreeGroup.freeGroupCongr (letters r))).trans (signs r)

theorem generator_value (r : ℕ) (i : Fin (2*r+1)) :
    basis r (castGroup (rootSouth _) (generator i))=value r i := by
  rw [←BankBasis.equivalence_of _ i]
  change (signs r) (FreeGroup.map (letters r) ((BankBasis.equivalence _).symm
    ((castGroup (rootSouth _)).symm ((castGroup (rootSouth _)) ((BankBasis.equivalence _) (FreeGroup.of i))))))=_
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,FreeGroup.map.of]
  exact FreeGroup.lift_apply_of ..

private def word (r n : ℕ) (h : n≤r) : SurfaceFree r :=
  (List.ofFn fun i : Fin n => ⁅FreeGroup.of (Letter.a (⟨i.val,by omega⟩ : Fin r)),
    FreeGroup.of (Letter.b (⟨i.val,by omega⟩ : Fin r))⁆).prod

private theorem handles (r n : ℕ) (h : n≤r) :
    SeamLongitudes.handles (value r) n (by omega)=word r n h := by
  induction n with
  | zero => simp [SeamLongitudes.handles,word]
  | succ n ih =>
    let j : Fin r:=⟨n,by omega⟩
    change SeamLongitudes.handles _ n _ * ⁅value r (idx (.a j)),(value r (idx (.b j)))⁻¹⁆ = _
    rw [ih (by omega),value_idx,value_idx]
    simp only [signed,inv_inv]
    unfold word
    rw [List.ofFn_succ',List.prod_concat]
    rfl

/-- Both boundary markings for a genus-r surface with two boundary
components, in the common annular direction of the HNN gluing. -/
theorem boundary_values (r : ℕ) :
    basis r (SeamLongitudes.exceptional r)=(surfaceCut r).plus ∧
    basis r (SeamLongitudes.main (2*r+1) (by omega))=(surfaceCut r).minus := by
  obtain ⟨main,other⟩:=SeamLongitudes.odd_eval r (basis r).toMonoidHom _ (generator_value r)
  have last : value r (PageGaps.lastDisk r)=firstBoundary r :=value_idx (Letter.c (r:=r))
  refine ⟨other.trans last,?_⟩
  change (basis r) (SeamLongitudes.main (2*r+1) _)⁻¹=_ at main
  rw [map_inv,last,handles r r le_rfl] at main
  have result := inv_injective main
  simpa only [surfaceCut,secondBoundary,inv_inv,word] using result

end EmbeddedSurfaces.Geometry.Seed.ArcMarkedPolygon
#print axioms EmbeddedSurfaces.Geometry.Seed.ArcMarkedPolygon.generator_value
#print axioms EmbeddedSurfaces.Geometry.Seed.ArcMarkedPolygon.boundary_values
