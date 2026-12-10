import IntrinsicChronology

/-! An actual access through the cut determines the bank change and the
entire based stable letter. The inverse letter follows the annulus radially
from the negative bank, then comes back along this chosen spanning path. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open HNNLongitude SurgerySpan RimIncidence
variable {S : ClosedOriented 2} (A : Site S)
variable (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
  (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1))
local notation "P" => A.nativeCover conn
local notation "C" => A.nativeCut conn essential
local notation "E" => A.nativePresentation conn essential
abbrev tip := (P).leftInclusion () true ((P).overlapBasepoint () true)
abbrev Span := Path (P).center (tip A conn)
variable (a : Span A conn)

def bankChange : (P).CenterGroup := toLoop (.mk a ▷ ((P).leftPath () true).symm)

/-- The radial path lies in the geometric annulus at angle one. -/
def radial : Arrow A.nativeBank (tip A conn).val :=
  (((P).rightPath () false).map (into ((P).V ()))).symm ▷
    ((P).rightPath () true).map (into ((P).V ()))

def circuit : Loops S.carrier A.nativeBank :=
  toLoop (radial A conn ▷ ((.mk a : Arrow _ _).map (into (P).U)).symm)

private theorem letter {Q R : Type*} [Group Q] [Group R] (C₀ : Cut R) (p : Q ≃* C₀.extension) (u : R) :
    HNNLongitude.crossing (BankChange.cut C₀ u) (BankChange.presentation C₀ u p)=
      cutInclusion C₀ p u*HNNLongitude.crossing C₀ p := by
  change p.symm (BankChange.marking C₀ u HNNExtension.t)=p.symm (HNNExtension.of u)*p.symm HNNExtension.t
  rw [BankChange.letter,map_mul]

/-- The adjusted HNN letter is the inverse of the physical circuit, with
equality in the common based surface group. -/
theorem signed_crossing :
    HNNLongitude.crossing (BankChange.cut C (bankChange A conn a))
      (BankChange.presentation C (bankChange A conn a) E)=(circuit A conn a)⁻¹ := by
  let p:=bankChange A conn a
  have vin : cutInclusion C E p=(P).fromU p :=
    ((E).symm_apply_eq).mpr (AnnularCut.cut_inclusion ..).symm
  have st : HNNLongitude.crossing C E=(P).stableLetter () true :=
    ((E).symm_apply_eq).mpr (AnnularCut.stable_letter ..).symm
  rw [letter,show cutInclusion C E (bankChange A conn a)=_ from vin,st]
  letI : PathConnectedSpace ↥((AnnularCut.removed A.cylinder A.cutoff.d)ᶜ):=(P).connU
  have neg : (P).leftPath () false=.refl (P).center := Transport.normalizedPathClass_self _
  apply toPathClass_injective
  rw [toPathClass_mul]
  change (Path.Homotopic.Quotient.refl A.nativeBank ▷ ((.mk a ▷ ((P).leftPath () true).symm).map (into (P).U)) ▷
    (Path.Homotopic.Quotient.refl A.nativeBank).symm) ▷ 
    ((((P).leftPath () true).map (into (P).U) ▷ (((P).rightPath () true).map (into ((P).V ()))).symm) ▷
      (((P).leftPath () false).map (into (P).U) ▷ (((P).rightPath () false).map (into ((P).V ()))).symm).symm)=_
  rw [neg]
  change _=(radial A conn ▷ ((.mk a : Arrow _ _).map (into (P).U)).symm).symm
  have erase {Z : Type} [TopologicalSpace Z] {x y z : Z} (p : Arrow x y) (k : Arrow y z) :
      p.symm ▷ (Path.Homotopic.Quotient.refl x ▷ (p ▷ k))=k := by
    rw [Path.Homotopic.Quotient.refl_trans,←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]
  simp [radial,rev_trans,map_rev,map_trans,Path.Homotopic.Quotient.trans_assoc]
  apply congrArg (fun t : Arrow (tip A conn).val A.nativeBank => ((.mk a : Arrow _ _).map (into (P).U)) ▷ t)
  exact erase (((P).leftPath () true).map (into (P).U))
    ((((P).rightPath () true).map (into ((P).V ()))).symm ▷ ((P).rightPath () false).map (into ((P).V ())))

/-- The following cut, with independently chosen basing, is linked once
its based turn is the transported actual circuit (up to sign and conjugacy). -/
theorem follows (M : IntrinsicCut A) (change : M.bankChange=bankChange A conn a)
    (D : CutAt (Loops S.carrier A.nativeBank)) (u : Loops S.carrier A.nativeBank)
    (matchCurve : D.curve=MulAut.conj u (circuit A conn a) ∨ D.curve=MulAut.conj u (circuit A conn a)⁻¹) :
    Follows M.cut D := by
  refine ⟨u,?_⟩
  rw [M.crossing,change,signed_crossing A conn M.essential a,inv_inv]
  exact matchCurve.symm
end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.signed_crossing
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.follows
