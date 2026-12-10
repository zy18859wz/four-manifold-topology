import PhysicalCutEntry
import EmbeddedSurfaces.Geometry.RimCommonCore

/-! Build a marked site from a three-path traversal across its actual
annulus and a boundary-compatible basis of the adjusted cut vertex. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace EmbeddedSurfaces.Geometry.Rim.History
open HNNLongitude SurgerySpan RecognizedTower NormalUpdate RoofStep RimIncidence Cutoff Amalgam
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type}
  (labels : I → MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i)) (B : Embedded S X) (A : Site S)
  (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
  (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1))
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "emb" => AnnularCutTraversal.embedding c
local notation "wide" => AnnularCut.thick_connected A.cylinder emb (s).d (s).hd.le conn
local notation "P" => AnnularCutTraversal.diagram c s wide
local notation "q" => (P).basepoint
local notation "C" => AnnularCut.cut A.cylinder emb (s).d (s).hd.le wide essential
local notation "pr" => AnnularCut.presentation A.cylinder emb (s).d (s).hd.le wide essential
local notation "curve₀" => AnnularCut.positiveCore A.cylinder emb (s).d (s).hd.le wide essential
local notation "localμ" => meridian (s).normalCircle 1
local notation "u₀" => Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1)

/-- On the native negative bank, a physical traversal determines the bank
change. A single isomorphism on this adjusted cut vertex, preserving both
signed boundary generators, then produces the chronological cut entry. -/
theorem Embedded.cutSite_of_paths
    (x : (P).E () false) (y : (P).E () true)
    (a : Path q x.val) (m : Path x.val y.val) (b : Path y.val q)
    (ha : ∀ t,a t∈(AnnularCut.removed A.cylinder (s).d)ᶜ)
    (hm : ∀ t,m t∈range A.cylinder) (hb : ∀ t,b t∈(AnnularCut.removed A.cylinder (s).d)ᶜ)
    (i : I) (ε : ℤˣ) (F : Loops _ ((s).normalCircle 1) ≃* (labels i).carrier)
    (positive : F localμ=(labels i).mark.meridian)
    (signed : (F u₀)⁻¹=(knots i).longitude^(ε:ℤ)) :
    ∃ v : (P).CenterGroup, ∀ (r : ℕ) (_ : r≠0) (basis : (P).CenterGroup ≃* FreeBoundary.SurfaceFree r),
      basis (BankChange.cut C v).plus=(surfaceCut r).plus →
      basis (BankChange.cut C v).minus=(surfaceCut r).minus →
      ∃ e : Entry I (Loops S.carrier q), e.label=i ∧ e.sign=ε ∧ e.cut.rank=r ∧ e.cut.curve=curve₀ ∧
        Nonempty (CutSite labels knots q B A e) ∧
        ∀ d : CutAt (Loops S.carrier q), d.curve=toLoop (.mk ((a.trans m).trans b)) → Follows e.cut d := by
  obtain ⟨lead,hq,_,_,src,_,ins⟩:=section_hnn_positive_access c s B.tube A.framed (B.aligned A) conn essential
  let leftEdge:=oldEdge c s
  let rightEdge:=RimSurgery.knotEdge localμ
  let f:=(left leftEdge rightEdge).comp ((oldMark c s B.tube (B.aligned A) 1 lead).symm.toMonoidHom.comp (B.push q))
  let g:=(normalMark c s B.tube A.framed (B.aligned A) 1 lead hq).toMonoidHom.comp ((B.next A).push q)
  let z:=(right leftEdge rightEdge (u₀,1))⁻¹
  have adapt:=adaptPaths A.cylinder emb (s).d (s).hd.le wide essential f g z ins x y a m b ha hm hb
  obtain ⟨v,uniform⟩:=GeometricCut.of_adapted C pr f g z adapt
  refine ⟨v,fun r hr basis pos neg=>?_⟩
  obtain ⟨k,rank,core,next,ins'⟩:=uniform r hr basis pos neg
  let e : Entry I (Loops S.carrier q):=⟨i,k,ε⟩
  refine ⟨e,rfl,rfl,rank,core,⟨?_⟩,next⟩
  refine ⟨1,lead,hq,src.trans core.symm,F,positive,-1,?_,?_⟩
  · simpa only [Units.val_neg,Units.val_one,zpow_neg_one] using signed
  · rw [show ((-1:ℤˣ):ℤ)= -1 from rfl,zpow_neg_one]
    exact ins'
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.cutSite_of_paths
