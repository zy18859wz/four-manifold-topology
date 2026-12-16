module

public import Brunnian.Cyclic.Definition
public import Brunnian.Branched.Covers

/-!
# Diffeomorphism invariance of Definition 4.2

Postcompose the projection, retaining the covering manifold, the lifted
element, its actual surgery and the witnessing embedding. This proves
invariance without a classification theorem for covers, surgery existence,
any hypothesis on orientation, or even the restriction lemma.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

variable {M N T : Four} {v : HOne M} {d : ℕ}

def Cover.changeTarget (p : Cover T M) (a : Emb M N) (ha : IsDiff a.f M.pts N.pts) :
    Cover T N where
  f := a.f ∘ p.f
  π := a.π.comp p.π
  induced := a.induced.comp p.induced
  maps := ha.maps.comp p.maps
  onto := ha.onto.comp p.onto
  cover := p.cover.homeomorph_comp ha.homeo
  localDiff := (LocalDiffOn.of_diff ha).comp p.localDiff

theorem Emb.hOne_comp (k : Emb M N) (j : Emb T M) (v : HOne T) :
    (k.comp j).hOne v = k.hOne (j.hOne v) := by
  change Group.Abelianization.map (k.π.comp j.π) v = _
  rw [← Group.Abelianization.map_comp]
  rfl

theorem Detects.changeTarget (h : Detects M v d) (a : Emb M N)
    (ha : IsDiff a.f M.pts N.pts) : Detects N (a.hOne v) d := by
  obtain ⟨hd,y,χ,hy,hv,hχ,T,p,hp,z,hz,hs⟩ := h
  let e := a.equiv (a.bijective ha)
  let ψ := χ.comp e.symm.toMonoidHom
  refine ⟨hd,e y,ψ,hy.map e,hv.map a.hOne,?_,T,p.changeTarget a ha,?_,z,?_,hs⟩
  · change χ (e.symm (e y)) = _
    rwa [e.symm_apply_apply]
  · ext x
    change (∃ w, e (p.π w) = x) ↔ χ (e.symm x) = 1
    change _ ↔ e.symm x ∈ χ.ker
    rw [← hp]
    exact ⟨fun ⟨w,hw⟩ => ⟨w,e.eq_symm_apply.mpr hw⟩,
      fun ⟨w,hw⟩ => ⟨w,e.eq_symm_apply.mp hw⟩⟩
  · change e (p.π z) = _
    rw [hz,map_pow]

theorem detects_diffeomorphism (a : Emb M N) (ha : IsDiff a.f M.pts N.pts)
    (v : HOne M) (d : ℕ) : Detects M v d ↔ Detects N (a.hOne v) d := by
  refine ⟨fun h => h.changeTarget a ha,fun h => ?_⟩
  obtain ⟨g,hg,hl,_⟩ := ha.inverse_exists
  let b := Emb.ofMap N M hg.toIsEmb
  have H := h.changeTarget b hg
  rw [← Emb.hOne_comp,Emb.hOne_ext (b.comp a) (Emb.id M) hl] at H
  change Detects M (Group.Abelianization.map (MonoidHom.id M.π) v) d at H
  rwa [Group.Abelianization.map_id] at H

theorem cyclicSurgery_invariant (a : Emb M N) (ha : IsDiff a.f M.pts N.pts)
    (v : HOne M) (d : ℕ) :
    (signedClass v,d) ∈ cyclicSurgery M ↔
      (signedClass (a.hOne v),d) ∈ cyclicSurgery N := by
  rw [mem_cyclicSurgery,mem_cyclicSurgery]
  exact detects_diffeomorphism a ha v d

theorem cyclicSurgery_image (a : Emb M N) (ha : IsDiff a.f M.pts N.pts) :
    (fun z => (a.hOne '' z.1,z.2)) '' cyclicSurgery M = cyclicSurgery N := by
  ext ⟨A,d⟩
  constructor
  · rintro ⟨⟨A,d⟩,⟨v,rfl,hv⟩,he⟩
    rw [← he]
    exact ⟨a.hOne v,by simp [signedClass],hv.changeTarget a ha⟩
  · rintro ⟨x,rfl,hx⟩
    obtain ⟨v,rfl⟩ := (a.equiv (a.bijective ha)).abelianizationCongr.surjective x
    exact ⟨(signedClass v,d),mem_cyclicSurgery.mpr ((detects_diffeomorphism a ha v d).mpr hx),
      by change (a.hOne '' signedClass v,d) = (signedClass (a.hOne v),d)
         simp [signedClass]⟩

end Brunnian
