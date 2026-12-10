import PolygonSurgeryHistory

/-! Detect a final local knot even when an equivalence between two
embeddings reverses the chosen normal coordinate. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.RecognizedTower
open MarkedRecognition
variable {P I : Type} [Group P] {s z : State.{0} P} {labels : I→MarkedGroup.{0}} {rec : List (I×P)}

def MarkedGroup.reversed (K : MarkedGroup.{0}) : MarkedGroup.{0} where
  carrier:=K.carrier
  mark:=⟨K.mark.character⁻¹,K.mark.meridian⁻¹,by simp [K.mark.positive]⟩

theorem invert_realizes {G K : Type*} [Group G] [Group K] {m : G} {k : K} {C : Subgroup G} {u : C}
    (w : Realizes m k C u) : Realizes m⁻¹ k⁻¹ C u⁻¹ := by
  obtain ⟨a,e⟩:=w.meridian
  obtain ⟨f,h⟩:=w.quotientMark
  refine { w with meridian:=⟨a,?_⟩,quotientMark:=⟨f,?_⟩ }
  · change (u:G)⁻¹=_; rw [e,map_inv]
  · change f ((QuotientGroup.mk' (Subgroup.center C)) u⁻¹)=_
    rw [map_inv,map_inv]; exact congrArg Inv.inv h

theorem signed_obstruction {G H K : MarkedGroup.{0}} (present : ¬Absent G K)
    (missing : Absent H K) (reverseMissing : Absent H K.reversed) :
    ¬∃ e : G.carrier ≃* H.carrier,e G.mark.meridian=H.mark.meridian ∨ e G.mark.meridian=H.mark.meridian⁻¹ := by
  rintro ⟨e,h|h⟩
  · exact (no_marked_isomorphism_of_present_absent _ _ _ present missing) ⟨e,1,by simpa using h⟩
  · apply present
    intro C u w
    have w':=invert_realizes (w.map e)
    rw [h,inv_inv] at w'
    exact reverseMissing _ _ w'

theorem History.excludes (H : History s labels z rec) (K : MarkedGroup.{0})
    (nonmeta : ∃ a b : commutator K.carrier,¬Commute a b)
    (old : Absent s.toMarkedGroup K)
    (different : ∀ i∈rec.map Prod.fst,¬∃ e : (labels i).carrier ≃* K.carrier,e (labels i).mark.meridian=K.mark.meridian) :
    Absent z.toMarkedGroup K := by
  induction H with
  | start => exact old
  | add history i d fresh t ih =>
    apply t.absent_after K nonmeta (different i (by simp))
    exact ih (fun j hj=>different j (by simp [hj]))
end EmbeddedSurfaces.RecognizedTower

namespace EmbeddedSurfaces.Geometry.Rim.History
open RecognizedTower SurgerySpan Labels RimIncidence
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type} {q : S.carrier}
  {labels : I→MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)}
  (B : Embedded S X) (n : B.NormalizedAt q) (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
  (L : List (MarkedSite labels knots q)) (d : BasedCurve S q)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)
  (first : ∀ M∈L.head?,d.cls=M.site.coreCurve.cls) (adj : L.IsChain MarkedSite.Linked) (nd : (L.map MarkedSite.label).Nodup)

include faith tf clean reflects first adj nd in
theorem Embedded.foreign_label (K : MarkedGroup.{0}) (nonmeta : ∃ a b : commutator K.carrier,¬Commute a b)
    (old : Absent (B.state q n).toMarkedGroup K)
    (different : ∀ M∈L,¬∃ e : (labels M.label).carrier ≃* K.carrier,e (labels M.label).mark.meridian=K.mark.meridian) :
    let sites:=L.map MarkedSite.site
    let Y:=B.perform sites
    Absent (Y.state q (B.normalized_history q sites n)).toMarkedGroup K := by
  let entries:=L.map MarkedSite.entry
  have mat:=MarkedSite.head_class labels knots q L first
  have ready : ∀ e∈entries.head?,Ready labels (B.state_normalized q n faith tf) e := by
    intro e he
    exact (B.initial_of_signed_class q n faith tf e.cut d.element clean reflects (mat e he)).ready labels knots e rfl
  obtain ⟨G,⟨H⟩,_,J,mer,_⟩:=B.recognized_history labels knots q n faith tf _ entries
    (MarkedSite.cuts L B) ready (MarkedSite.follows L adj) ((MarkedSite.entry_labels L).symm ▸ nd)
  apply (absent_congr J mer).mpr
  apply H.excludes K nonmeta old
  intro i hi
  obtain ⟨e,he,hi⟩:=List.mem_map.mp hi
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
  obtain ⟨M,hm,rfl⟩:=List.mem_map.mp hx
  subst i
  exact different M hm
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.RecognizedTower.signed_obstruction
#print axioms EmbeddedSurfaces.RecognizedTower.History.excludes
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.foreign_label
