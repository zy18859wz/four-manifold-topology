module

public import Brunnian.AtlasSpectrum.Core
public import Brunnian.Cyclic.Closed

/-!
# Comparison of the cyclic tests

Both implications keep the actual power equation and character kernel.
The ambient realization of a witnessing cover exists by Whitney since
its number of sheets is the order of the target of the character.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function

variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E} (P : Realization A)
    {x : E} {v : HOne P.body} {d : ℕ}

theorem detects_of_embedded (x : E) (h : Detects P.body v d) :
    A.Detects x (P.abIso x v) d := by
  obtain ⟨hd,y,χ,hy,hv,hχ,T,q,hq,g,hg,ho⟩ := h
  let R := native T
  let p := R.recoverCover P q
  obtain ⟨z,hz⟩ := p.onto x
  let a := R.basing z
  obtain ⟨b,hb,hr⟩ := R.cover_subgroup P p q (R.recoverCover_apply P q) a hz
  let e := P.basedLoops b
  refine ⟨e y,?_,hd,hy.map e,χ.comp e.symm.toMonoidHom,?_,
    T.pts,inferInstance,inferInstance,Atlas.native T,p,z,hz,?_,
    R.basedLoops a g,?_,R.canOperate_of_embedded a ho⟩
  · have h := hv.map (P.abIso x)
    rw [P.abIso_of b] at h
    exact h
  · exact (congrArg χ (e.symm_apply_apply y)).trans hχ
  · refine hr.symm.trans ((congrArg (Subgroup.map e.toMonoidHom) hq).trans ?_)
    ext k
    change k ∈ χ.ker.map e.toMonoidHom ↔ e.symm k ∈ χ.ker
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (e.symm_apply_apply t).symm ▸ ht
    · intro h
      exact ⟨e.symm k,h,e.apply_symm_apply k⟩
  · exact (hb g).symm.trans ((congrArg e hg).trans (map_pow e y d))

theorem detects_iff (W : Whitney) (x : E) (v : HOne P.body) (d : ℕ) :
    A.Detects x (P.abIso x v) d ↔ Detects P.body v d := by
  refine ⟨?_,P.detects_of_embedded x⟩
  rintro ⟨y,hv,hd,hy,χ,hχ,T,t,c,D,p,z,hz,hp,g,hg,ho⟩
  let _ : NeZero d := ⟨by omega⟩
  have hdeg : p.Degree d := (p.degree_iff_at hz).mpr
    ⟨by omega,by rw [hp,Branched.character_index hχ]⟩
  let _ := P.identify.t2Space
  let _ := P.identify.symm.isInducing.secondCountableTopology
  let _ := hausdorff p.cover
  let _ := p.countable ⟨d,hdeg⟩
  let _ := D.path
  obtain ⟨R⟩ := exists_of_whitney W le_rfl D
  let q := R.realizeCover P p
  let a := R.basing z
  obtain ⟨b,hb,hr⟩ := R.cover_subgroup P p q (R.realizeCover_apply P p) a hz
  let e := P.basedLoops b
  obtain ⟨u,rfl⟩ := e.surjective y
  obtain ⟨s,rfl⟩ := (R.basedLoops a).surjective g
  refine ⟨hd,u,χ.comp e.toMonoidHom,?_,?_,hχ,R.body,q,?_,s,?_,(R.canOperate_iff W a s).mp ho⟩
  · exact e.symm_apply_apply u ▸ hy.map e.symm
  · apply (Signed.map_iff (P.abIso x)).mp
    rw [P.abIso_of b]
    exact hv
  · ext k
    change k ∈ q.π.range ↔ e k ∈ χ.ker
    rw [← hp,← hr]
    constructor
    · intro h
      exact ⟨k,h,rfl⟩
    · rintro ⟨w,hw,he⟩
      exact e.injective he ▸ hw
  · exact e.injective ((hb s).trans (hg.trans (map_pow e u d).symm))

theorem cyclic_eq (W : Whitney) (x : E) :
    A.cyclicSurgery x =
      (fun z => (P.abIso x '' z.1,z.2)) '' cyclicSurgery P.body := by
  have im (v : HOne P.body) : P.abIso x '' signedClass v = signedClass (P.abIso x v) := by
    simp [signedClass]
  ext ⟨s,d⟩
  constructor
  · rintro ⟨w,rfl',hw⟩
    obtain ⟨v,rfl⟩ := (P.abIso x).surjective w
    refine ⟨(signedClass v,d),mem_cyclicSurgery.mpr ((P.detects_iff W x v d).mp hw),?_⟩
    exact Prod.ext ((im v).trans rfl'.symm) rfl
  · rintro ⟨⟨t,k⟩,⟨v,hv,hd⟩,e⟩
    rw [← e]
    exact ⟨P.abIso x v,(congrArg (fun u => P.abIso x '' u) hv).trans (im v),
      P.detects_of_embedded x hd⟩

end Brunnian.Classifying.Realization
