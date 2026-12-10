import IXBordered

/-! Richards' one-circle extension suffices. The second circle's signed
degree is forced by an ordinary circle-valued test map on the cut. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Seed SurfaceBanks Seed.ProductMarking Rim Rim.History Rim.History.ArcMarked
open private parametrization parametrization_apply read_bank degree_congr from VIIIBoundaryClassification
open private collar_change from VIIIPairedCollars

/-- Any self-homeomorphism of one boundary component of a compact bordered
surface extends with the other components invariant as sets (Richards (B)). -/
def OneBoundaryExtension : Prop := ∀ (X : Type) [TopologicalSpace X] (p : Bool → C(Circle,X)),
    Surface p → ∀ u : Circle≃ₜCircle, ∃ h : X ≃ₜ X,
    (∀ z,h (p false z)=p false (u z)) ∧ h '' range (p true)=range (p true)

private theorem same_homotopy (a b : Circle≃ₜCircle) (deg : signedDegree (a:C(_,_))=signedDegree (b:C(_,_))) :
    (a:C(Circle,Circle)).Homotopic (b:C(Circle,Circle)) := by
  obtain ⟨J,ha,hb⟩:=boundary_isotopy a b deg
  exact ⟨{ toFun:=fun x=>(J.atTime x.1).val x.2
           continuous_toFun:=J.forward
           map_zero_left:=fun z=>congrArg (fun e : Circle≃ₜCircle=>e z) ha
           map_one_left:=fun z=>congrArg (fun e : Circle≃ₜCircle=>e z) hb }⟩

theorem reader_of_equal {X : Type} [TopologicalSpace X] (p : Bool→C(Circle,X)) (Q : C(X,Circle))
    (u : Bool→Circle≃ₜCircle) (hom : ∀ b,(Q.comp (p b)).Homotopic (u b:C(_,_)))
    (eqn : signedDegree (u false:C(_,_))=signedDegree (u true:C(_,_))) :
    ∃ f : C(X,Circle),∀ b,(f.comp (p b)).Homotopic (.id Circle) := by
  let k:C(Circle,Circle):=(u false).symm
  refine ⟨k.comp Q,?_⟩
  intro b
  have h : (Q.comp (p b)).Homotopic (u false:C(_,_)) := by
    cases b
    · exact hom false
    · exact (hom true).trans (same_homotopy _ _ eqn.symm)
  have hh:=ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl k) h
  have e : k.comp (u false:C(_,_))=.id Circle := by apply ContinuousMap.ext; intro z; exact (u false).symm_apply_apply z
  rw [e] at hh
  exact hh

theorem correct_second {X : Type} [TopologicalSpace X] (p : Bool→C(Circle,X))
    (S : Surface p) (one : OneBoundaryExtension) (c : Collars p)
    (same : ∀ Q : C(X,Circle),signedDegree (Q.comp (p false))=signedDegree (Q.comp (p true)))
    (f : C(X,Circle)) (test : ∀ b,(f.comp (p b)).Homotopic (.id Circle))
    (u : Bool→Circle≃ₜCircle) (du : signedDegree (u false:C(_,_))=signedDegree (u true:C(_,_))) :
    ∃ H : X ≃ₜ X,∀ b z,H (p b z)=p b (u b z) := by
  let :=S.hausdorff
  let :=S.compact
  obtain ⟨h,hneg,hpos⟩:=one X p S (u false)
  let a := (h:C(X,X)).comp (p true)
  have he : range a=range (p true) := (range_comp h (p true)).trans hpos
  let v:=parametrization a (p true) (h.isEmbedding.comp (S.embedded true)) (S.embedded true) he
  have hv (z : Circle) : h (p true z)=p true (v z) := (parametrization_apply a (p true) (h.isEmbedding.comp (S.embedded true)) (S.embedded true) he z).symm
  have transfer (b : Bool) (w : Circle≃ₜCircle) (eqn : ∀ z,h (p b z)=p b (w z)) :
      signedDegree ((f.comp (h:C(X,X))).comp (p b))=signedDegree (w:C(Circle,Circle)) := by
    have val : (f.comp (h:C(X,X))).comp (p b)=(f.comp (p b)).comp (w:C(Circle,Circle)) := by
      apply ContinuousMap.ext; intro z; exact congrArg f (eqn z)
    rw [val]; apply degree_congr
    simpa only [ContinuousMap.id_comp] using ContinuousMap.Homotopic.comp (test b) (.refl (w:C(Circle,Circle)))
  have equal := (transfer false (u false) hneg).symm.trans ((same (f.comp (h:C(X,X)))).trans (transfer true v hv))
  obtain ⟨changeBank,along,off⟩:=collar_change (c.chart true) (c.embedded true) (c.opens true)
    (u true) v (du.symm.trans equal)
  refine ⟨h.trans changeBank,?_⟩
  intro b z
  cases b
  · change changeBank (h (p false z))=_
    rw [hneg]; apply off
    exact fun bad=>disjoint_left.mp c.disjoint ⟨(0,u false z),c.boundary false _⟩ bad
  · change changeBank (h (p true z))=_
    rw [hv]
    simpa only [c.boundary] using along z
end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.reader_of_equal
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.correct_second
