import PreliminarySpectrum

/-! Persistence of nonabelian old-stage centralizers of derived elements
through later rim surgeries (v2, Lemma 10.10). -/
namespace EmbeddedSurfaces.ProductRecognition
open Alexander Amalgam MarkedRecognition TauCeti MulAction
universe u
variable {G K : Type u} [Group G] [Group K] {a : Marking G} {b : Marking K}
  {h : G} {hc : Commute a.meridian h} (hyp : Conditions (K := K) a h hc)

include hyp

private theorem outside_edge (x : G) (hd : x ∈ commutator G) (hne : x ≠ 1)
    (hab : ∃ s t : Subgroup.centralizer {x}, ¬Commute s t)
    (p : G) : MulAut.conj p x ∉ (Rim.oldEdge a h hc).range := by
  rintro ⟨⟨s,z⟩,he⟩
  have hzero : a.character h = 1 := Group.Abelianization.commutator_le_ker a.character hyp.nullHomology
  have hxzero : a.character x = 1 := Group.Abelianization.commutator_le_ker a.character hd
  have hs := congrArg a.character he
  rw [Rim.character_oldEdge a h hc hzero] at hs
  have hs1 : s = 1 := by simpa [MulAut.conj_apply,hxzero] using hs
  subst s
  change a.meridian ^ (0 : ℤ) * h ^ z.toAdd = _ at he
  rw [zpow_zero,one_mul] at he
  have ht : z.toAdd ≠ 0 := by
    intro ht
    rw [ht,zpow_zero] at he
    exact hne ((MulAut.conj p).injective (he.symm.trans (MulAut.conj p).map_one.symm))
  obtain ⟨s,t,hn⟩ := hab
  let f := MulAut.conj p
  have mem (w : Subgroup.centralizer {x}) : f w ∈ (Rim.oldEdge a h hc).range := by
    apply hyp.transporter 0 z.toAdd ht (f w)
    rw [zpow_zero,one_mul,he,mul_assoc,← ((Subgroup.mem_centralizer_singleton_iff.mp w.property).map f).eq,
      inv_mul_cancel_left,← he]
    exact ⟨(1,z),by change a.meridian ^ (0 : ℤ) * h ^ z.toAdd = _; simp⟩
  obtain ⟨u,hu⟩ := mem s
  obtain ⟨v,hv⟩ := mem t
  apply hn
  apply (commute_map_iff (f := f.toMonoidHom.comp (Subgroup.centralizer {x}).subtype)
    (f.injective.comp (Subgroup.centralizer {x}).subtype_injective)).mp
  change Commute (f s) (f t)
  rw [← hu,← hv]
  exact (Commute.all u v).map _

/-- Every nontrivial old derived element with nonabelian old centralizer
keeps exactly that centralizer. This also applies to every nonzero power
of an earlier rim-circle generator with such a centralizer. -/
theorem persistent_centralizer (x : G) (hd : x ∈ commutator G) (hne : x ≠ 1)
    (hab : ∃ s t : Subgroup.centralizer {x}, ¬Commute s t) :
    Subgroup.centralizer {oldVertex a b h hc x} =
      (Subgroup.centralizer {x}).map (oldVertex a b h hc) := by
  let l := Rim.oldEdge a h hc
  let j := RimSurgery.knotEdge b.meridian
  let i := left l j
  let r := Rim.toOld a b h hc
  have hri : Function.LeftInverse r i := retract_left _ _ _ _
  let T := Segment.tree l j hyp.edgeInjective (Rim.proj_split b).injective
  let v := T.src (Segment.baseDart l j hyp.edgeInjective (Rim.proj_split b).injective)
  have hstab : stabilizer _ v = i.range := Segment.source_stabilizer _ _ _ _
  have xv : i x ∈ stabilizer _ v := hstab ▸ (show i x ∈ i.range from ⟨_,rfl⟩)
  have noDart (e : T.E) : i x ∉ stabilizer _ e := by
    intro he
    obtain ⟨q,hq⟩ := Segment.dart_stabilizer l j hyp.edgeInjective (Rim.proj_split b).injective e
    rw [hq] at he
    obtain ⟨_,⟨c,rfl⟩,he⟩ := he
    change MulAut.conj q (i (l c)) = i x at he
    have he' := congrArg r he
    simp only [MulAut.conj_apply,map_mul,map_inv] at he'
    rw [hri (l c),hri x] at he'
    apply outside_edge hyp x hd hne hab (r q)⁻¹
    exact ⟨c,by change l c = _; simp [← he',mul_assoc]⟩
  ext g
  constructor
  · intro hg
    have cv : g ∈ stabilizer _ v := by
      change g • v = v
      by_contra hn
      obtain ⟨e,_,hle⟩ := T.exists_src_eq_and_stabilizer_inf_le hn
      apply noDart e (hle ⟨?_,xv⟩)
      change i x • g • v = g • v
      rw [← mul_smul,← (Subgroup.mem_centralizer_singleton_iff.mp hg).eq,mul_smul,mem_stabilizer_iff.mp xv]
    rw [hstab] at cv
    obtain ⟨c,rfl⟩ := cv
    refine ⟨c,Subgroup.mem_centralizer_singleton_iff.mpr ?_,rfl⟩
    exact (commute_map_iff hri.injective).mp (Subgroup.mem_centralizer_singleton_iff.mp hg)
  · rintro ⟨c,hc,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((Subgroup.mem_centralizer_singleton_iff.mp hc).map i)

/-- Earlier realizing pairs persist with exactly the images of both marks.
This is the forward implication complementary to the inherited-label
result of the one-surgery recognition theorem. -/
theorem persist_pair {F : Type*} [Group F] {m : F} {C : Subgroup G} {u : C}
    (hr : Realizes a.meridian m C u) :
    let i := oldVertex a b h hc
    Realizes (coreMeridian a b h hc) m (C.map i) ((i.subgroupMap C) u) := by
  let i := oldVertex a b h hc
  let r := Rim.toOld a b h hc
  have hi : Function.Injective i := (show Function.LeftInverse r i from retract_left _ _ _ _).injective
  let e := C.equivMapOfInjective i hi
  obtain ⟨x,hd,hne,hC⟩ := hr.centralizer
  obtain ⟨q,hq⟩ := hr.meridian
  obtain ⟨s,t,hst⟩ := hr.nonabelian
  obtain ⟨z⟩ := hr.cyclicCenter
  obtain ⟨f,hf⟩ := hr.quotientMark
  constructor
  · refine ⟨i x,?_,fun he => hne (hi (he.trans i.map_one.symm)),?_⟩
    · have mem := Subgroup.mem_map_of_mem i hd
      rw [map_commutator_eq] at mem
      exact Subgroup.commutator_mono le_top le_top mem
    · rw [hC,persistent_centralizer hyp x hd hne (hC ▸ hr.nonabelian)]
  · refine ⟨i q,?_⟩
    change i u.val = _
    have hm : coreMeridian a b h hc = i a.meridian :=
      ConcreteRimStep.meridian_identification a b (MonoidHom.id G) h hc
    rw [hq,hm]
    simp [MulAut.conj_apply]
  · exact ⟨e s,e t,fun h => hst ((commute_map_iff e.injective).mp h)⟩
  · exact ⟨(Subgroup.centerCongr e.symm).trans z⟩
  · refine ⟨(QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq _)).trans f,?_⟩
    change f (QuotientGroup.mk (e.symm (e u))) = m
    simpa using hf

end EmbeddedSurfaces.ProductRecognition

#print axioms EmbeddedSurfaces.ProductRecognition.persistent_centralizer
#print axioms EmbeddedSurfaces.ProductRecognition.persist_pair
