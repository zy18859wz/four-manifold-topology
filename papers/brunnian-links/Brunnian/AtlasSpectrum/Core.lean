module

public import Brunnian.AtlasSpectrum.Basings
public import Brunnian.Cyclic.Motion

/-!
# Free cores and successful operations

The comparison works for every path from the old basepoint to the
new one. A change in the embedded element by conjugation is absorbed
by the path allowed in a representative of the core.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function CategoryTheory

variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E} (P : Realization A)
    {x y : E} {u : V → E} {a : V → V}

theorem basedLoops_cancel (b : P.Basing x) (c : P.Basing y) (g : P.body.π) :
    (b.symm ≪≫ c).conj (P.basedLoops b g) = P.basedLoops c g := by
  change (b.symm ≪≫ c).conj (b.conj (Matched.via P.identify P.body.base g)) = _
  rw [Iso.trans_conj,Iso.symm_self_conj]
  rfl

theorem represents_iff (b : P.Basing x) (g : P.body.π)
    (hu : ∀ z ∈ sphere 1, a z = P.point (u z)) :
    A.Represents x u (P.basedLoops b g) ↔ Represents P.body a g := by
  constructor
  · rintro ⟨C,f,e,c,hC,hu',hf,hg⟩
    let R := native C
    let r := R.basedLoops (R.basing C.base)
    have he (z : C.pts) : a (R.point z) = P.point (f z) :=
      (hu z (hC.le z.property)).trans (congrArg P.point (hu' z).symm)
    let i := Emb.ofMap C P.body ((R.full_embedding_iff P f he).mp hf)
    obtain ⟨d,hd⟩ := R.based_induced P f i.induced he (R.basing C.base)
    let t := i.π (r.symm (e zGen))
    have hr : Represents P.body a t := ⟨C,i,e.trans r.symm,hC,rfl,rfl⟩
    have ht : P.basedLoops (d ≪≫ c) t = P.basedLoops b g := by
      rw [P.basedLoops_trans]
      exact (congrArg c.conj (hd (r.symm (e zGen)))).trans
        ((congrArg (c.conj ∘ FundamentalGroup.map f C.base)
          (r.apply_symm_apply (e zGen))).trans hg)
    obtain ⟨v,hv⟩ := isConj_iff.mp (P.conjugate_of_eq ht)
    exact hv ▸ hr.conj v
  · rintro ⟨C,i,e,hC,rfl,hg⟩
    let R := native C
    let r := R.basedLoops (R.basing C.base)
    obtain ⟨f,hf,he,_⟩ := R.recover P i
    obtain ⟨d,hd⟩ := R.based_induced P f i.induced he (R.basing C.base)
    refine ⟨C,f,e.trans r,d.symm ≪≫ b,hC,fun z => P.inj ?_,hf,?_⟩
    · exact (he z).symm.trans (hu z (hC.le z.property))
    · exact (congrArg (d.symm ≪≫ b).conj (hd (e zGen)).symm).trans
        ((P.basedLoops_cancel d b _).trans (congrArg (P.basedLoops b) hg))

/-- Recover the charted operation using the native atlas on the new manifold. -/
theorem canOperate_of_embedded (b : P.Basing x) {g : P.body.π}
    (h : CanOperate P.body g) : A.CanOperate x (P.basedLoops b g) := by
  obtain ⟨Y,a,v,r,hg,hs,hY⟩ := h
  let Q := native Y
  have ha (z : V) (hz : z ∈ sphere 1) : a z = P.point ((P.decode ∘ a) z) :=
    (P.point_decode (inside_subset (hs.emb.maps (Bing.core_sub hz)))).symm
  exact ⟨Y.pts,inferInstance,inferInstance,Atlas.native Y,P.decode ∘ a,Q.decode ∘ v,
    Q.decode ∘ r ∘ P.point,(P.represents_iff b g ha).mpr hg,
    P.surgery_recover Q hs,Q.faithful_iff.mpr hY⟩

theorem canOperate_iff (W : Whitney) (b : P.Basing x) (g : P.body.π) :
    A.CanOperate x (P.basedLoops b g) ↔ CanOperate P.body g := by
  refine ⟨?_,P.canOperate_of_embedded b⟩
  rintro ⟨F,t,c,B,u,v,r,hg,hs,hB⟩
  obtain ⟨Q⟩ := hB.realization W
  exact ⟨Q.body,P.point ∘ u,Q.point ∘ v,P.express Q r,
    (P.represents_iff b g (u := u) (a := P.point ∘ u) (fun _ _ => rfl)).mp hg,
    P.surgery_express Q hs,Q.faithful_iff.mp hB⟩

end Brunnian.Classifying.Realization
