module

public import Brunnian.Branched.Complete

/-!
# The cyclic surgery witness from the covering link

We choose the basing of the ordinary cover to make its square on the
compact exteriors commute on fundamental groups. This specifies the
character and the exact lifted power, including its basing. The final
statement permits any basing of the marked inclusion downstairs.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set CoverGroups
open Multiplicative (ofAdd)

namespace Branched

theorem finite_basis_element {ι G : Type} [Finite ι] [Group G]
    (b : FreeGroup ι ≃* G) (i : ι) : BasisElement (b (FreeGroup.of i)) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨_,(FreeGroup.freeGroupCongr e.symm).trans b,e i,?_⟩
  rw [MulEquiv.trans_apply,FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,e.symm_apply_apply]

/-- Equality in H₁ only needs agreement on the chosen boundary component. -/
theorem meridian_homology {X Y : Four} {x : X.π} {u v : V → V}
    (h : Meridian X u x) (k l : Emb X Y)
    (hk : EqOn (k.f ∘ u) v seam) (hl : EqOn (l.f ∘ u) v seam) :
    Group.Abelianization.of (k.π x) = Group.Abelianization.of (l.π x) := by
  obtain ⟨C,j,e,hC,hj,rfl⟩ := h
  have he : EqOn (l.comp j).f (k.comp j).f C.pts := by
    intro z hz
    have hs := hC.le hz
    change l.f (j.f z) = k.f (j.f z)
    rw [hj hs]
    exact (hl hs).trans (hk hs).symm
  obtain ⟨g,hg⟩ := ((l.comp j).induced.congr he).conjugate (k.comp j).induced
  have hp := hg (e zGen)
  rw [Emb.comp_apply,Emb.comp_apply] at hp
  rw [hp,map_mul,map_mul,map_inv,mul_comm (Group.Abelianization.of g),mul_inv_cancel_right]

end Branched

namespace BranchedLink

variable {ι : Type} [DecidableEq ι] {D : LinkData ι}
    {b : FreeGroup ι ≃* D.X.π} {i : ι} {d : ℕ} [NeZero d] (B : BranchedLink D b i d)

/-- Rebase the ordinary cover, retaining its map of manifolds. -/
theorem commuting_cover (k : Emb D.X D.Y) (l : Emb B.F.X B.F.Y)
    (hk : IsDiff k.f D.X.pts (drill handle D.Y.pts D.v)) (hk' : LeftInvOn D.p k.f D.X.pts)
    (hl : IsDiff l.f B.F.X.pts (drill handle B.F.Y.pts B.F.v))
    (hl' : LeftInvOn B.F.p l.f B.F.X.pts) :
    ∃ P : Cover B.F.Y D.Y, P.f = B.surgery.P.f ∧
      ∀ x, P.π (l.π x) = k.π (B.p.π x) := by
  have he : EqOn (B.surgery.P.f ∘ l.f) (k.f ∘ B.p.f) B.F.X.pts := by
    intro z hz
    obtain ⟨hu,hq⟩ := B.surgery.exterior _ (hl.maps hz)
    apply D.outside.inj hu (hk.maps (B.p.maps hz))
    rw [hk' (B.p.maps hz),hq,hl' hz,B.pMap]
  obtain ⟨w,hw⟩ := ((B.surgery.P.induced.comp l.induced).congr he).conjugate
    (k.induced.comp B.p.induced)
  exact ⟨{B.surgery.P with π := _, induced := B.surgery.P.induced.conj w},rfl,
    fun x => (hw x).symm⟩

/-- The transported character has exactly the chosen covering subgroup. -/
theorem surgery_character (k : Emb D.X D.Y) (l : Emb B.F.X B.F.Y)
    (hk : Bijective k.π) (hl : Surjective l.π)
    (P : Cover B.F.Y D.Y) (hp : ∀ x, P.π (l.π x) = k.π (B.p.π x)) :
    ∃ χ : D.Y.π →* CyclicGroup d,
      χ (k.π (b (FreeGroup.of i))) = ofAdd 1 ∧ P.π.range = χ.ker ∧
      P.π (l.π (B.c (FreeGroup.of none))) = k.π (b (FreeGroup.of i)) ^ d := by
  let e := k.equiv hk
  let c := (character i d).comp b.symm.toMonoidHom
  let χ := c.comp e.symm.toMonoidHom
  have hc (x) : χ (k.π x) = c x := by
    change c (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  refine ⟨χ,?_,?_,?_⟩
  · rw [hc]
    simp [c,character_apply_self]
  · ext y
    obtain ⟨x,rfl⟩ := hk.2 y
    rw [MonoidHom.mem_ker,hc,← MonoidHom.mem_ker,show c.ker = B.p.π.range from B.range.symm]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨t,rfl⟩ := hl z
      rw [hp] at hz
      exact ⟨t,hk.1 hz⟩
    · rintro ⟨t,rfl⟩
      exact ⟨l.π t,hp t⟩
  · rw [hp,B.project,decode_none,powerLift_val,map_pow,map_pow]

/-- The surgery of the entire covering link supplies the target in
Definition 4.2. The surviving sign does not depend on basing paths. -/
theorem detects [Finite ι] (H : Branched.Inputs) (hb : MeridianBasis D.X D.u b)
    (k : Emb D.X D.Y) (he : EqOn (k.f ∘ D.u i) (D.v i) seam)
    (fit : FitsJ B.Λ.Y) :
    Detects D.Y (Group.Abelianization.of (k.π (b (FreeGroup.of i)))) d := by
  obtain ⟨j,hj,hj₁,hj₂,hj₃⟩ := D.in_surgery H.surgery H.standard
  obtain ⟨l,hl,hl₁,hl₂,hl₃⟩ := B.F.in_surgery H.surgery H.standard
  obtain ⟨P,_,hp⟩ := B.commuting_cover j l hj₂ hj₃ hl₂ hl₃
  obtain ⟨χ,hχ,hr,hx⟩ := B.surgery_character j l hj hl.2 P hp
  obtain ⟨v,p,hp⟩ := B.surgery.operate
  exact ⟨B.model.order,_,χ,(Branched.finite_basis_element b i).map (j.equiv hj),
    Or.inl (Branched.meridian_homology (hb i) k j he (hj₁ i)),hχ,_,P,hr,_,hx,
    B.Λ.Y,_,v,p,((((B.marked none).map l).congr (hl₁ none)).tubeWord H.standard
      (Basis.into_region (B.F.surgery.old.emb none))).represents H.circle,hp,fit⟩

end BranchedLink
end Brunnian
