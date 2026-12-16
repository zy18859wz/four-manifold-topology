module

public import Brunnian.Branched.Pullback

/-!
# The character of the restricted covering

In the exterior of the branch sphere alone, the meridian of that
sphere generates the infinite cyclic group. Every other meridian bounds
in a cap. Comparing the actual induced homomorphisms, and then indices,
determines the subgroup of the restricted covering.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set CoverGroups

variable {ι : Type} {D : LinkData ι} {i : ι} {E : Four} {u q : V → V} {x : E.π} {d : ℕ}

theorem generator (P : HandleFacts) (he : Diffeomorphic E.pts handle)
    (hu : IsEmb u cap (int4 (sphere 4))) (hb : bd4 E.pts = u '' seam) (h : Meridian E u x) :
    ∃ e : Zed ≃* E.π, e zGen = x := by
  obtain ⟨B,hB⟩ := P.model
  obtain ⟨k,hk,bk⟩ := Emb.of_diffeomorphic E B (hB.symm ▸ he)
  obtain ⟨C,a,e,hC,ha,rfl⟩ := h
  have hd : IsDiff a.f C.pts (bd4 E.pts) := by
    rw [hC,hb]
    exact (hu.on_image Basis.seam_cap rfl).congr ha
  have bi := Partner.iso_through_boundary (P.seamIso hB) (k.comp a)
    ((hk.on_edge 4).comp hd)
  exact ⟨e.trans (a.equiv (Partner.iso_before k a bk bi)),rfl⟩

theorem killed (P : Sources) (h : Meridian E u x) (hu : IsEmb u cap E.pts) : x = 1 := by
  obtain ⟨B,hB,hsc⟩ := P.capBody
  obtain ⟨C,a,e,hC,ha,rfl⟩ := h
  let k := Emb.ofMap B E (f := u) (by rw [hB]; exact hu)
  let r := Emb.incl C B (by rw [hC,hB]; exact Basis.seam_cap)
  have he : EqOn (k.comp r).f a.f C.pts := fun _ hz => (ha (hC.le hz)).symm
  obtain ⟨g,hg⟩ := ((k.comp r).induced.congr he).conjugate a.induced
  rw [hg,Emb.comp_apply,hsc.elim (r.π _) 1,map_one,mul_one,mul_inv_cancel]

variable [DecidableEq ι] (b : FreeGroup ι ≃* D.X.π)

theorem character_forget (P : Sources) (hb : MeridianBasis D.X D.u b)
    (hE : Diffeomorphic E.pts handle) (hpts : E.pts = sphere 4 \ D.u i '' int4 cap)
    (hbd : bd4 E.pts = D.u i '' seam) (f : Emb D.X E) (hf : f.f = id) (d : ℕ) :
    ∃ e : Zed ≃* E.π,
      ∀ w, reduction e d (f.π w) = character i d (b.symm w) := by
  have hm (k : ι) := (hb k).map f
  simp only [hf,id_comp] at hm
  obtain ⟨e,he⟩ := generator P.standard hE (D.tubes.emb i) hbd (hm i)
  have heq : ((reduction e d).comp f.π).comp b.toMonoidHom = character i d := by
    apply FreeGroup.ext_hom
    intro k
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
    by_cases h : k = i
    · rw [h,← he,reduction_gen,character_apply_self]
    · have he' := killed P (hm k) (by rw [hpts]; exact other_cap D ⟨k,h⟩)
      rw [he',map_one,character_apply_ne _ _ h]
  refine ⟨e,fun w => ?_⟩
  obtain ⟨z,rfl⟩ := b.surjective w
  rw [b.symm_apply_apply]
  exact DFunLike.congr_fun heq z

namespace FullSystem

variable [NeZero d] (W : FullSystem D i d q)

theorem restricted_range (H : Inputs) (hb : MeridianBasis D.X D.u b)
    (hE : Diffeomorphic (sphere 4 \ D.u i '' int4 cap) handle)
    (p : Cover W.F.X D.X) (hp : p.f = q) (hdeg : p.Degree d) :
    p.π.range = ((character i d).comp b.symm.toMonoidHom).ker := by
  obtain ⟨Y,_,hY,_,_,hy⟩ := cut_tube H.links W.branch.base
  obtain ⟨X,_,hX,_⟩ := cut_tube H.links W.branch.lift
  let f := Emb.incl D.X Y (by rw [hY]; exact exterior_sub D i)
  let r := Emb.incl W.F.X X (by rw [hX]; exact exterior_sub W.F none)
  have hq : SmoothCoverOn d q X.pts Y.pts := by rw [hX,hY]; exact W.branch.exterior
  obtain ⟨c,hc,_⟩ := hq.pointed
  obtain ⟨e,he⟩ := character_forget b H.toSources hb (hY.symm ▸ hE) hY hy f rfl d
  have hkr := index_subgroup e (indexTheorem hq (hc ▸ c.induced)).2
  have ceq : EqOn (c.f ∘ r.f) (f.f ∘ p.f) W.F.X.pts := by
    rw [hp,hc]
    exact fun _ _ => rfl
  obtain ⟨g,hg⟩ := ((c.induced.comp r.induced).congr ceq).conjugate (f.induced.comp p.induced)
  refine same_index ?_ (indexTheorem (SmoothCoverOn.of_cover p hdeg) p.induced).2
    (character_index (x := b (FreeGroup.of i)) (by simp))
  rintro _ ⟨x,rfl⟩
  have hr : c.π (r.π x) ∈ (reduction e d).ker :=
    hkr ▸ show c.π (r.π x) ∈ c.π.range from ⟨_,rfl⟩
  change character i d (b.symm (p.π x)) = 1
  rw [← he]
  have heq : f.π (p.π x) = g * c.π (r.π x) * g⁻¹ := hg x
  rw [heq,cyclic_comm e g,mul_inv_cancel_right]
  exact MonoidHom.mem_ker.mp hr

end FullSystem
end Brunnian.Branched
