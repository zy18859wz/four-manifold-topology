import ArcMarkedCompactComparison
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! Abelianizing the reglued surface leaves the 2r+1 cut generators
and the single transverse generator free. This includes the annulus case. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen commutatorElement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open HNNLongitude FreeBoundary SurgerySpan Seed

namespace SurfaceAbelianization
variable (r : ℕ)
local notation "C" => surfaceCut r
abbrev Word := FreeGroup (Option (Letter r))
private def readVertex : SurfaceFree r →* Group.Abelianization (Word r) :=
  Group.Abelianization.of.comp (FreeGroup.map Option.some)
private theorem same : readVertex r (C).plus=readVertex r (C).minus := by
  change _=readVertex r (secondBoundary r)⁻¹
  simp [surfaceCut,secondBoundary,map_list_prod,List.map_ofFn,Function.comp_def,map_commutatorElement,commutatorElement_def,mul_comm,mul_left_comm,mul_assoc,List.ofFn_const]

private def readWord : (C).extension →* Group.Abelianization (Word r) :=
  HNNExtension.lift (readVertex r) (Group.Abelianization.of (FreeGroup.of none)) (by
    rintro ⟨z,n,hn⟩
    subst z
    let p : Subgroup.zpowers (C).plus :=⟨(C).plus,Subgroup.mem_zpowers _⟩
    have eqn : ((C).glue (p^n) : SurfaceFree r)=(C).minus^n := by
      rw [map_zpow,Subgroup.coe_zpow,(C).orientation]
    change _ * readVertex r ((C).plus^n)=readVertex r ((C).glue (p^n) : SurfaceFree r) * _
    rw [eqn,map_zpow,map_zpow,same,mul_comm])

private def writeWord : Word r →* (C).extension := FreeGroup.lift (fun x=>match x with
  | none => HNNExtension.t
  | some i => HNNExtension.of (FreeGroup.of i))

/-- The transverse generator is indexed by none, and a cut generator by some. -/
def equivalence : Group.Abelianization (C).extension ≃* Group.Abelianization (Word r) := by
  let read:=Group.Abelianization.lift (readWord r)
  let write:=Group.Abelianization.map (writeWord r)
  have left : write.comp read=MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext
    apply HNNExtension.hom_ext
    · apply FreeGroup.ext_hom
      intro i
      change write (readWord r (HNNExtension.of (FreeGroup.of i)))=Group.Abelianization.of _
      simp [readWord,readVertex,write,writeWord,Group.Abelianization.map_of]
    · change write (readWord r HNNExtension.t)=Group.Abelianization.of _
      simp [readWord,write,writeWord,Group.Abelianization.map_of]
  have right : read.comp write=MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext
    apply FreeGroup.ext_hom
    rintro (_|i)
    · change read (Group.Abelianization.of (writeWord r (FreeGroup.of none)))=Group.Abelianization.of _
      simp [read,readWord,writeWord,Group.Abelianization.lift_apply_of]
    · change read (Group.Abelianization.of (writeWord r (FreeGroup.of (some i))))=Group.Abelianization.of _
      simp [read,readWord,readVertex,writeWord,Group.Abelianization.lift_apply_of]
  exact {read with invFun:=write,left_inv:=DFunLike.congr_fun left,right_inv:=DFunLike.congr_fun right}

def countEquiv : Option (Letter r) ≃ Fin (2*r+2) := by
  let e : Option (Letter r) ≃ (Fin r ⊕ Fin r) ⊕ Fin 2 :=
    {toFun:=fun x=>match x with
      | some (.a i) => .inl (.inl i)
      | some (.b i) => .inl (.inr i)
      | some .c => .inr 0
      | none => .inr 1
     invFun:=fun x=>match x with
      | .inl (.inl i) => some (.a i)
      | .inl (.inr i) => some (.b i)
      | .inr j => if j=0 then some .c else none
     left_inv:=by rintro (_|(_|_|_)) <;> simp
     right_inv:=by rintro ((i|i)|j) <;> first | rfl | (fin_cases j <;> rfl) }
  exact e.trans (((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr (by omega)))

end SurfaceAbelianization

variable {S : ClosedOriented 2} {A : Site S} {conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ}
  {a : Span A conn} {r : ℕ} (M : Comparison A conn a r)

/-- The HNN presentation at arbitrary rank, including rank zero before
the nondegeneracy test in the surgery algorithm. -/
def Comparison.surfacePresentation : Loops S.carrier A.nativeBank ≃* (surfaceCut r).extension := by
  let C:=A.nativeCut conn M.essential
  let c:=bankChange A conn a
  let e:=M.pageEquiv.trans (ArcMarkedPolygon.basis r)
  obtain ⟨hp,hm⟩:=M.marked M.essential
  obtain ⟨bp,bm⟩:=ArcMarkedPolygon.boundary_values r
  exact (BankChange.presentation C c (A.nativePresentation conn M.essential)).trans
    (BoundaryBasis.equivalence (BankChange.cut C c) (surfaceCut r) e
      ((congrArg (ArcMarkedPolygon.basis r) hp).trans bp) ((congrArg (ArcMarkedPolygon.basis r) hm).trans bm))

def Comparison.abelianization :
    Additive (Group.Abelianization (Loops S.carrier A.nativeBank)) ≃ₗ[ℤ] (Fin (2*r+2) → ℤ) := by
  let e:=(M.surfacePresentation.abelianizationCongr.trans (SurfaceAbelianization.equivalence r)).trans
    (FreeGroup.freeGroupCongr (SurfaceAbelianization.countEquiv r)).abelianizationCongr
  let l : Additive (Group.Abelianization (Loops S.carrier A.nativeBank)) ≃+ FreeAbelianGroup (Fin (2*r+2)):=e.toAdditive
  exact (l.trans (FreeAbelianGroup.equivFinsupp _)).toIntLinearEquiv.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _)

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.SurfaceAbelianization.equivalence
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.surfacePresentation
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.abelianization
