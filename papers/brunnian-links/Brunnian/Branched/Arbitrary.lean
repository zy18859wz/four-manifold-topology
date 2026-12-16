module

public import Brunnian.Branched.Guided

/-!
# Continuous lifts at arbitrary points

For a normal covering we transport the subgroup condition to any
specified pair of points using connectedness. For a simply connected
source the range condition is automatic for every covering.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open CategoryTheory Function Set FundamentalGroupoid

variable {A E Y : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
    {y : Y}

theorem map_of_rfl (p : C(E,Y)) (u : E) :
    FundamentalGroup.mapOfEq p (rfl : p u = p u) = FundamentalGroup.map p u := by
  apply MonoidHom.ext
  intro w
  rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

theorem moved_range [PathConnectedSpace E] (p : C(E,Y)) (u : E)
    (e : mk (p u) ≅ mk y) {ψ : FundamentalGroup E u →* FundamentalGroup Y y}
    (hψ : ∀ w, e.conj (FundamentalGroup.map p u w) = ψ w)
    (v : E) {y' : Y} (hv : p v = y') :
    ∃ c : mk y' ≅ mk y, ∀ g, g ∈ (FundamentalGroup.mapOfEq p hv).range ↔
      c.conj g ∈ ψ.range := by
  subst y'
  rw [map_of_rfl]
  let t : mk v ≅ mk u := (Groupoid.isoEquivHom _ _).symm
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath v u))
  let c := (FundamentalGroupoid.map p).mapIso t ≪≫ e
  have he (w) : c.conj (FundamentalGroup.map p v w) = ψ (t.conj w) := by
    unfold c
    rw [← hψ]
    refine (Iso.trans_conj ((FundamentalGroupoid.map p).mapIso t) e _).trans ?_
    apply congrArg e.conj
    exact End.ext ((FundamentalGroupoid.map p).map_conj t w).symm
  refine ⟨c,fun g => ?_⟩
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(he w).symm⟩
  · rintro ⟨w,hw⟩
    obtain ⟨a,rfl⟩ := t.conj.surjective w
    exact ⟨a,c.conj.injective ((he a).trans hw)⟩

theorem change_normal {y' : Y} (c e : mk y' ≅ mk y) {N : Subgroup (FundamentalGroup Y y)}
    (hn : N.Normal) (g : FundamentalGroup Y y') (hg : c.conj g ∈ N) :
    e.conj g ∈ N := by
  let a := c.symm ≪≫ e
  have he : e.conj g = a.conj (c.conj g) := by
    rw [Iso.trans_conj,Iso.symm_self_conj]
  rw [he]
  let t : FundamentalGroup Y y := End.of a.hom
  have ht : t⁻¹ = End.of a.inv := by
    apply inv_eq_of_mul_eq_one_left
    exact congrArg End.of a.hom_inv_id
  have h := hn.conj_mem _ hg t
  rw [ht] at h
  convert h using 1
  apply End.ext
  simp only [Iso.conj_apply_asHom,End.mul_asHom]
  rfl

theorem normal_lift [PathConnectedSpace A] [LocallyPathConnectedSpace A] [PathConnectedSpace E]
    (p : C(E,Y)) (hp : IsCoveringMap p) (u : E) (e : mk (p u) ≅ mk y)
    (a : C(A,Y)) (z : A) (c : mk (a z) ≅ mk y)
    {ψ : FundamentalGroup E u →* FundamentalGroup Y y}
    {φ : FundamentalGroup A z →* FundamentalGroup Y y}
    (hψ : ∀ w, e.conj (FundamentalGroup.map p u w) = ψ w)
    (hφ : ∀ w, c.conj (FundamentalGroup.map a z w) = φ w)
    (hn : ψ.range.Normal) (hr : φ.range ≤ ψ.range)
    (w : A) (v : E) (hv : p v = a w) :
    ∃ l : C(A,E), l w = v ∧ p ∘ l = a := by
  obtain ⟨e',he⟩ := moved_range p u e hψ v hv
  obtain ⟨c',hc⟩ := moved_range a z c hφ w rfl
  rw [map_of_rfl] at hc
  have hle : (FundamentalGroup.map a w).range ≤ (FundamentalGroup.mapOfEq p hv).range :=
    fun g hg => (he g).mpr (change_normal c' e' hn g (hr ((hc g).mp hg)))
  exact (hp.existsUnique_continuousMap_lifts_of_range_le hv hle).exists

theorem continuousLift : ContinuousLift := by
  intro X Y Z p hn f φ hφ hr z hz x hx he
  let := Z.locallyPathConnected
  obtain ⟨P,hP,e,he'⟩ := p.induced
  have hp : IsCoveringMap P := by
    rw [show (P : X.pts → Y.pts) = p.maps.restrict p.f X.pts Y.pts from
      funext fun x => Subtype.ext (hP x)]
    exact p.cover
  obtain ⟨a,ha,c,hc⟩ := hφ
  let w : Z.pts := ⟨z,hz⟩
  let v : X.pts := ⟨x,hx⟩
  have hv : P v = a w := Subtype.ext ((hP v).trans (he.trans (ha w).symm))
  obtain ⟨L,hL,hl⟩ := normal_lift P hp X.base e a Z.base c he' hc hn hr w v hv
  refine ⟨ambient L,?_,?_,?_,?_⟩
  · intro t ht
    rw [ambient_apply L ⟨t,ht⟩]
    exact (L _).property
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr (fun t => (ambient_apply L t).symm)
  · intro t ht
    let t' : Z.pts := ⟨t,ht⟩
    change p.f (ambient L t'.val) = f t'.val
    rw [ambient_apply,← hP]
    exact (congrArg Subtype.val (congrFun hl t')).trans (ha t')
  · exact (ambient_apply L w).trans (congrArg Subtype.val hL)

theorem simpleLift : SimpleLift := by
  intro n d X Y A f h ht a ha x hx he
  let := A.locallyPathConnected
  let v : X.pts := ⟨x,hx⟩
  let p : C(X.pts,Y.pts) := ⟨h.maps.restrict f X.pts Y.pts,h.cover.continuous⟩
  have hv : p v = ha.map A.base := Subtype.ext he
  have hle : (FundamentalGroup.map ha.map A.base).range ≤
      (FundamentalGroup.mapOfEq p hv).range := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (1 : A.π),map_one]
    exact Subgroup.one_mem _
  obtain ⟨L,⟨hL,hl⟩,_⟩ := h.cover.existsUnique_continuousMap_lifts_of_range_le hv hle
  have hm : MapsTo (ambient L) A.pts X.pts := by
    intro z hz
    rw [ambient_apply L ⟨z,hz⟩]
    exact (L _).property
  have hc : ContinuousOn (ambient L) A.pts := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr (fun t => (ambient_apply L t).symm)
  have hp : EqOn (f ∘ ambient L) a A.pts := by
    intro z hz
    rw [comp_apply,ambient_apply L ⟨z,hz⟩]
    exact congrArg Subtype.val (congrFun hl ⟨z,hz⟩)
  exact ⟨_,IsEmb.of_lift h.localDiff ha hm hc hp,hp,(ambient_apply L _).trans
    (congrArg Subtype.val hL)⟩

end Brunnian.Branched
