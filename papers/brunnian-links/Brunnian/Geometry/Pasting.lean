module

public import Brunnian.Geometry.Pieces

/-!
# Pasting homeomorphisms

The overlap must map *onto* the target overlap. We paste both inverses
explicitly. The chosen homeomorphism is retained as an ambient formula,
including on each face of the source decomposition.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {X Y A B A' B' : Region} {f g : V → V}

theorem paste_eqOn (h : EqOn f g (A ∩ B)) :
    ∃ p : V → V, EqOn p f A ∧ EqOn p g B := by
  classical
  refine ⟨A.piecewise f g,piecewise_eqOn _ _ _,fun x hx => ?_⟩
  by_cases ha : x ∈ A
  · exact (piecewise_eqOn _ _ _ ha).trans (h ⟨ha,hx⟩)
  exact piecewise_eqOn_compl _ _ _ ha

namespace TopIso

theorem congr (h : TopIso f X Y) (he : EqOn g f X) : TopIso g X Y := by
  obtain ⟨r,hr,hc,hl,hf⟩ := h.inverse
  exact ⟨fun _ hx => (he hx).symm ▸ h.maps hx,h.continuous.congr he,r,hr,hc,
    fun _ hx => (congrArg r (he hx)).trans (hl hx),
    fun _ hy => (he (hr hy)).trans (hf hy)⟩

def homeo (h : TopIso f X Y) : X ≃ₜ Y :=
  let r := h.inverse.choose
  let j := h.inverse.choose_spec
  ⟨⟨h.maps.restrict f X Y,j.1.restrict r Y X,
    fun x => Subtype.ext (j.2.2.1 x.property),fun y => Subtype.ext (j.2.2.2 y.property)⟩,
    h.continuous.domRestrict.subtype_mk _,j.2.1.domRestrict.subtype_mk _⟩

theorem induces {n m : ℕ} {P : Body n} {Q : Body m} (h : TopIso f P.pts Q.pts) :
    ∃ e : P.π ≃* Q.π, Induces P Q f e.toMonoidHom :=
  Induces.homeo P Q h.homeo (fun _ => rfl)

theorem join (ha : TopIso f A A') (hb : TopIso g B B')
    (ca : IsCompact A) (cb : IsCompact B) (h : EqOn f g (A ∩ B))
    (meet : f '' (A ∩ B) = A' ∩ B') (lhs : A ∪ B = X) (rhs : A' ∪ B' = Y) :
    ∃ p, TopIso p X Y ∧ EqOn p f A ∧ EqOn p g B := by
  subst X Y
  obtain ⟨p,pa,pb⟩ := paste_eqOn h
  have a := ha.congr pa
  have b := hb.congr pb
  obtain ⟨r,hr,rl,rr⟩ := a.inverse_exists
  obtain ⟨s,hs,sl,sr⟩ := b.inverse_exists
  have eq : EqOn r s (A' ∩ B') := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := meet.ge hy
    rw [← pa hx.1,rl hx.1,sl hx.2]
  obtain ⟨q,qa,qb⟩ := paste_eqOn eq
  have ca' : IsClosed A' := by
    rw [← a.image]
    exact (ca.image_of_continuousOn a.continuous).isClosed
  have cb' : IsClosed B' := by
    rw [← b.image]
    exact (cb.image_of_continuousOn b.continuous).isClosed
  refine ⟨p,⟨a.maps.union_union b.maps,a.continuous.union_of_isClosed b.continuous
    ca.isClosed cb.isClosed,q,(hr.congr qa).maps.union_union (hs.congr qb).maps,
    (hr.congr qa).continuous.union_of_isClosed (hs.congr qb).continuous ca' cb',?_,?_⟩,pa,pb⟩
  · rintro x (hx | hx)
    · exact (qa (a.maps hx)).trans (rl hx)
    · exact (qb (b.maps hx)).trans (sl hx)
  · rintro y (hy | hy)
    · exact (congrArg p (qa hy)).trans (rr hy)
    · exact (congrArg p (qb hy)).trans (sr hy)

end TopIso
end Brunnian
