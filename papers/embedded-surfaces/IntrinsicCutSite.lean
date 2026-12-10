import PhysicalCutEntry
import EmbeddedSurfaces.Geometry.RimCommonCore

/-! The based cut and its marked peripheral basis live entirely in the
parameter surface. The geometric insertion holds for every ambient embedding. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace EmbeddedSurfaces.Geometry.Rim.History
open HNNLongitude SurgerySpan RecognizedTower NormalUpdate RoofStep RimIncidence Cutoff Amalgam

variable {S : ClosedOriented 2} (A : Site S)

def Site.nativeBank : S.carrier := A.cylinder (1,-A.cutoff.d-1)
theorem Site.cylinder_open : IsOpenEmbedding A.cylinder :=
  A.annulus.symm.toOpenPartialHomeomorph.isOpenEmbedding A.full

variable (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
  (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1))
local notation "wide" => AnnularCut.thick_connected A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le conn
abbrev Site.nativeCover := AnnularCut.cover A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide
abbrev Site.nativeCut := AnnularCut.cut A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide essential
abbrev Site.nativePresentation := AnnularCut.presentation A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide essential

structure IntrinsicCut where
  connected : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ
  essential : Injective (onLoops (AnnularCut.core A.cylinder) 1)
  bankChange : (A.nativeCover connected).CenterGroup
  rank : ℕ
  positiveRank : rank≠0
  basis : (A.nativeCover connected).CenterGroup ≃* FreeBoundary.SurfaceFree rank
  plus : basis (BankChange.cut (A.nativeCut connected essential) bankChange).plus=(surfaceCut rank).plus
  minus : basis (BankChange.cut (A.nativeCut connected essential) bankChange).minus=(surfaceCut rank).minus

variable {A} (M : IntrinsicCut A)
local notation "C" => A.nativeCut M.connected M.essential
local notation "pr" => A.nativePresentation M.connected M.essential
local notation "adj" => BankChange.cut C M.bankChange
local notation "jp" => BankChange.presentation C M.bankChange pr

def IntrinsicCut.cut : CutAt (Loops S.carrier A.nativeBank) :=
  GeometricCut.standard adj jp M.rank M.positiveRank M.basis M.plus M.minus

def IntrinsicCut.entry {I : Type} (i : I) (ε : ℤˣ) : Entry I (Loops S.carrier A.nativeBank) :=
  ⟨i,M.cut,ε⟩

theorem IntrinsicCut.curve : M.cut.curve=HNNLongitude.curve C pr :=
  (GeometricCut.same_curve adj jp M.rank M.positiveRank M.basis M.plus M.minus).trans (BankChange.same_curve ..)

theorem IntrinsicCut.crossing : M.cut.crossing=HNNLongitude.crossing adj jp :=
  GeometricCut.same_letter adj jp M.rank M.positiveRank M.basis M.plus M.minus

private theorem changed {P R G : Type*} [Group P] [Group R] [Group G] (c : Cut R)
    (i : P ≃* c.extension) (v : R) (f g : P →* G) (z : G) (h : Inserted c i f g z) :
    Inserted (BankChange.cut c v) (BankChange.presentation c v i) f g z := by
  obtain ⟨hc,eqn⟩:=h
  obtain ⟨hc',same⟩:=BankChange.insertion c v (f.comp i.symm.toMonoidHom) z hc
  exact ⟨hc',(congrArg (fun j : c.extension →* G => j.comp (BankChange.marking c v).toMonoidHom) eqn).trans same⟩

variable {I : Type} {X : ClosedOriented 4}
/-- The same based entry supplies actual site data for any smooth tubular
embedding of this parameter surface, using its freshly constructed access. -/
theorem IntrinsicCut.realize (labels : I → MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i))
    (B : Embedded S X) (i : I) (ε : ℤˣ)
    (F : Loops _ (A.cutoff.normalCircle 1) ≃* (labels i).carrier)
    (positive : F (meridian A.cutoff.normalCircle 1)=(labels i).mark.meridian)
    (signed : (F (Seed.BasedDiskGroup.toCenter A.cutoff (A.framed.constantLongitude 1)))⁻¹=(knots i).longitude^(ε:ℤ)) :
    Nonempty (CutSite labels knots A.nativeBank B A (M.entry i ε)) := by
  let c:=B.block A
  let s:=A.cutoff
  obtain ⟨lead,hq,_,_,src,_,ins⟩:=section_hnn_positive_access c s B.tube A.framed (B.aligned A) M.connected M.essential
  let leftEdge:=oldEdge c s
  let rightEdge:=RimSurgery.knotEdge (meridian s.normalCircle 1)
  let f:=(left leftEdge rightEdge).comp ((oldMark c s B.tube (B.aligned A) 1 lead).symm.toMonoidHom.comp (B.push A.nativeBank))
  let g:=(normalMark c s B.tube A.framed (B.aligned A) 1 lead hq).toMonoidHom.comp ((B.next A).push A.nativeBank)
  let z:=(right leftEdge rightEdge (Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1),1))⁻¹
  have adjusted:=changed C pr M.bankChange f g z ins
  have finished:=GeometricCut.same_insertion adj jp M.rank M.positiveRank M.basis M.plus M.minus f g z adjusted
  refine ⟨⟨1,lead,hq,src.trans M.curve.symm,F,positive,-1,?_,?_⟩⟩
  · rw [show ((-1:ℤˣ):ℤ)= -1 from rfl,zpow_neg_one]
    exact signed
  · rw [show ((-1:ℤˣ):ℤ)= -1 from rfl,zpow_neg_one]
    exact finished
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.IntrinsicCut.curve
#print axioms EmbeddedSurfaces.Geometry.Rim.History.IntrinsicCut.crossing
#print axioms EmbeddedSurfaces.Geometry.Rim.History.IntrinsicCut.realize
