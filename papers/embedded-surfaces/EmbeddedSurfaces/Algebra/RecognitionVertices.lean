import EmbeddedSurfaces.Algebra.MarkedRecognition

/-! Localization of meridian-marked realizing pairs at old and new vertex
groups, used to turn the Bass–Serre trichotomy into an intrinsic criterion. -/

namespace EmbeddedSurfaces.MarkedRecognition
open RimSurgery
variable {G H K F : Type*} [Group G] [Group H] [Group K] [Group F]

/-- Replacing the ambient marked meridian by a conjugate preserves the
realization property. -/
theorem Realizes.changeMeridian {μ ν : G} {m : K} {C : Subgroup G} {u : C}
    (hr : Realizes μ m C u) (q : G) (hq : μ = MulAut.conj q ν) : Realizes ν m C u := by
  obtain ⟨p,hp⟩ := hr.meridian
  exact { hr with meridian := ⟨p*q,by simp [hp,hq,MulAut.conj_apply,mul_assoc]⟩ }

/-- Simultaneously conjugating the subgroup and marked element preserves
the realization with respect to the original ambient meridian. -/
theorem Realizes.conjugate {μ : G} {m : K} {C : Subgroup G} {u : C}
    (hr : Realizes μ m C u) (q : G) :
    Realizes μ m (C.map (MulAut.conj q).toMonoidHom) (((MulAut.conj q).subgroupMap C) u) :=
  (hr.map (MulAut.conj q)).changeMeridian q rfl

/-- A retract containing a realizing centralizer inherits the whole
realizing pair, including its meridian mark and the original commutator
witness reflected by the retraction. -/
theorem Realizes.in_retract (i : G →* H) (r : H →* G) (hri : Function.LeftInverse r i)
    {μ : G} {m : K} {C : Subgroup H} {u : C} (hr : Realizes (i μ) m C u)
    (hC : C ≤ i.range) : Realizes μ m (C.map r) ((r.subgroupMap C) u) := by
  have hir {x : H} (hx : x ∈ C) : i (r x) = x := by
    obtain ⟨z,rfl⟩ := hC hx
    rw [hri]
  let e := MulEquiv.ofBijective (r.subgroupMap C) (show Function.Bijective (r.subgroupMap C) from by
    constructor
    · intro a b he
      apply Subtype.ext
      calc
        (a : H) = i (r a) := (hir a.property).symm
        _ = i (r b) := congrArg i (congrArg Subtype.val he)
        _ = b := hir b.property
    · rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩)
  obtain ⟨x,hx,hn,hcent⟩ := hr.centralizer
  have hxc : x ∈ C := hcent ▸ Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl x)
  obtain ⟨q,hq⟩ := hr.meridian
  obtain ⟨a,b,hab⟩ := hr.nonabelian
  obtain ⟨zc⟩ := hr.cyclicCenter
  obtain ⟨k,hk⟩ := hr.quotientMark
  constructor
  · refine ⟨r x,?_,?_,?_⟩
    · have hmem := Subgroup.mem_map_of_mem r hx
      rw [map_commutator_of_surjective hri.surjective] at hmem
      exact hmem
    · intro he
      exact hn ((hir hxc).symm.trans (by rw [he,map_one]))
    · ext g
      constructor
      · rintro ⟨w,hw,rfl⟩
        rw [hcent] at hw
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          ((Subgroup.mem_centralizer_singleton_iff.mp hw).map r)
      · intro hg
        refine ⟨i g,?_,hri g⟩
        change i g ∈ C
        rw [hcent,Subgroup.mem_centralizer_singleton_iff,← hir hxc]
        exact (Subgroup.mem_centralizer_singleton_iff.mp hg).map i
  · refine ⟨r q,?_⟩
    change r u.val = _
    rw [hq,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv,hri]
  · exact ⟨e a,e b,fun h => hab ((commute_map_iff e.injective).mp h)⟩
  · exact ⟨(Subgroup.centerCongr e.symm).trans zc⟩
  · refine ⟨(QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq _)).trans k,?_⟩
    change k (QuotientGroup.mk (e.symm (e u))) = m
    simpa using hk

/-- If a nonabelian ambient centralizer is contained in a product vertex,
then it equals the whole product vertex, provided each nonidentity
knot-factor element has abelian centralizer. -/
theorem eq_product_of_centralizer_le (j : F × Cyclic →* H) (hj : Function.Injective j)
    (hF : ∀ k : F, k ≠ 1 → ∀ a b : F, Commute a k → Commute b k → Commute a b)
    (x : H) (hle : Subgroup.centralizer {x} ≤ j.range)
    (hn : ∃ a b : Subgroup.centralizer {x}, ¬Commute a b) :
    Subgroup.centralizer {x} = j.range := by
  obtain ⟨⟨k,z⟩,rfl⟩ := hle (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl x))
  apply le_antisymm hle
  have hk : k = 1 := by
    by_contra hk
    obtain ⟨a,b,hab⟩ := hn
    obtain ⟨u,hu⟩ := hle a.property
    obtain ⟨v,hv⟩ := hle b.property
    have com {w : F × Cyclic} (hw : j w ∈ Subgroup.centralizer {j (k,z)}) : Commute w.1 k :=
      ((commute_map_iff hj).mp (Subgroup.mem_centralizer_singleton_iff.mp hw)).map (MonoidHom.fst F Cyclic)
    have : Commute u v := Commute.prod
      (hF k hk u.1 v.1 (com (hu ▸ a.property)) (com (hv ▸ b.property))) (Commute.all _ _)
    apply hab
    apply Subtype.ext
    change a.val * b.val = b.val * a.val
    rw [← hu,← hv]
    exact (this.map j).eq
  subst k
  rintro _ ⟨v,rfl⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.prod (Commute.one_right v.1)
    (Commute.all v.2 z)).map j)

/-- A realizing pair localized at the new product vertex determines its
knot label and meridian. Ambient conjugacy of the mark is reflected into
the knot product by the separate meridian-reflection theorem. -/
theorem marked_product_unique (j : K × Cyclic →* G) (hj : Function.Injective j) (m : K)
    (hK : ∀ k : K, k ≠ 1 → ∀ a b : K, Commute a k → Commute b k → Commute a b)
    (hmark : ∀ v : K × Cyclic, (∃ q : G, j v = MulAut.conj q (j (m,1))) →
      ∃ p : K × Cyclic, v = MulAut.conj p (m,1))
    {m' : F} {C : Subgroup G} {u : C} (hr : Realizes (j (m,1)) m' C u) (hle : C ≤ j.range) :
    ∃ q : G, C = j.range.map (MulAut.conj q).toMonoidHom ∧ (u : G) = MulAut.conj q (j (m,1)) := by
  obtain ⟨x,_,_,hc⟩ := hr.centralizer
  have he : C = j.range := by
    apply hc.trans
    apply eq_product_of_centralizer_le j hj hK x (hc ▸ hle)
    exact hc ▸ hr.nonabelian
  obtain ⟨v,hv⟩ := hle u.property
  obtain ⟨p,hp⟩ := hmark v (hv ▸ hr.meridian)
  refine ⟨j p,?_,?_⟩
  · rw [he]
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨j (MulAut.conj p⁻¹ w),⟨_,rfl⟩,by simp [MulAut.conj_apply,mul_assoc]⟩
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨MulAut.conj p w,by simp [MulAut.conj_apply]⟩
  · rw [← hv,hp]
    simp [MulAut.conj_apply]


/-- Equality of the marked source pairs induces equality of their labels
up to marked isomorphism. -/
theorem labels_equivalent {μ : G} {m : K} {m' : F} {C : Subgroup G} {u : C}
    (hr : Realizes μ m C u) (hr' : Realizes μ m' C u) :
    ∃ e : K ≃* F, e m = m' := by
  obtain ⟨p,hp⟩ := hr.quotientMark
  obtain ⟨p',hp'⟩ := hr'.quotientMark
  exact ⟨p.symm.trans p',by simp [← hp,← hp']⟩

/-- A nonmetabelian label forces the realizing centralizer itself to
be nonmetabelian, by surjectivity on its actual derived subgroup. -/
theorem Realizes.nonmetabelian {μ : G} {m : K} {C : Subgroup G} {u : C}
    (hr : Realizes μ m C u) (hn : ∃ a b : commutator K, ¬Commute a b) :
    ∃ a b : commutator C, ¬Commute a b := by
  obtain ⟨e,_⟩ := hr.quotientMark
  let p := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center C))
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hm := map_commutator_of_surjective hp
  obtain ⟨a,b,hn⟩ := hn
  obtain ⟨s,hs,hs'⟩ := (show a.val ∈ (commutator C).map p from hm.symm.le a.property)
  obtain ⟨t,ht,ht'⟩ := (show b.val ∈ (commutator C).map p from hm.symm.le b.property)
  refine ⟨⟨s,hs⟩,⟨t,ht⟩,fun hc => hn ?_⟩
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  rw [← hs',← ht']
  exact ((hc.map (commutator C).subtype).map p).eq

/-- Move a subgroup contained in a conjugate vertex into the actual vertex. -/
theorem unconjugate_le {C B : Subgroup G} {q : G}
    (hc : C ≤ B.map (MulAut.conj q).toMonoidHom) :
    C.map (MulAut.conj q⁻¹).toMonoidHom ≤ B := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv,he⟩ := hc hx
  rw [← he]
  simpa [MulAut.conj_apply,mul_assoc] using hv

/-- In a group with a retraction onto the old vertex, no old realizing
pair, and reflected meridian conjugacy in the new product vertex, proving
that every candidate centralizer localizes at a vertex suffices for unique
simultaneous conjugacy. -/
theorem unique_of_localization {A : Type*} [Group A] (i : A →* G) (r : G →* A)
    (hri : Function.LeftInverse r i) (μ : A) (j : K × Cyclic →* G)
    (hj : Function.Injective j) (m : K) (hμ : j (m,1) = i μ)
    (hK : ∀ k : K, k ≠ 1 → ∀ a b : K, Commute a k → Commute b k → Commute a b)
    (hmark : ∀ v : K × Cyclic, (∃ q : G, j v = MulAut.conj q (j (m,1))) →
      ∃ p : K × Cyclic, v = MulAut.conj p (m,1))
    (noOld : ∀ (D : Subgroup A) (v : D), ¬Realizes μ m D v)
    {C : Subgroup G} {u : C} (hr : Realizes (j (m,1)) m C u)
    (localizes : ∃ q : G, C ≤ i.range.map (MulAut.conj q).toMonoidHom ∨
      C ≤ j.range.map (MulAut.conj q).toMonoidHom) :
    ∃ g : G, C = j.range.map (MulAut.conj g).toMonoidHom ∧ (u : G) = MulAut.conj g (j (m,1)) := by
  obtain ⟨q,hleft|hright⟩ := localizes
  · exact (noOld _ _ ((hμ ▸ hr.conjugate q⁻¹).in_retract i r hri (unconjugate_le hleft))).elim
  · obtain ⟨p,hp,hu⟩ := marked_product_unique j hj m hK hmark (hr.conjugate q⁻¹)
      (unconjugate_le hright)
    have hsub := congrArg (Subgroup.map (MulAut.conj q).toMonoidHom) hp
    have he := congrArg (MulAut.conj q) hu
    refine ⟨q*p,?_,?_⟩
    · have hid : ((1 : G ≃* G) : G →* G) = MonoidHom.id G := rfl
      simpa [Subgroup.map_map,← MulEquiv.toMonoidHom_trans,← MulAut.mul_def,← map_mul,hid] using hsub
    · simpa [MulAut.conj_apply,mul_assoc] using he

/-- Distinct marked labels can only come from the old group. The conjugating
element and the sufficiently small old vertex containing the entire pair
are recorded, with the original marking verified after retraction. -/
theorem inherit_distinct_of_localization {A : Type*} [Group A] (i : A →* G) (r : G →* A)
    (hri : Function.LeftInverse r i) (μ : A) (j : K × Cyclic →* G)
    (hj : Function.Injective j) (m : K) (hμ : j (m,1) = i μ)
    (hK : ∀ k : K, k ≠ 1 → ∀ a b : K, Commute a k → Commute b k → Commute a b)
    (hmark : ∀ v : K × Cyclic, (∃ q : G, j v = MulAut.conj q (j (m,1))) →
      ∃ p : K × Cyclic, v = MulAut.conj p (m,1))
    (known : Realizes (j (m,1)) m j.range ⟨j (m,1),⟨_,rfl⟩⟩)
    {m' : F} (distinct : ¬∃ e : K ≃* F, e m = m')
    {C : Subgroup G} {u : C} (hr : Realizes (j (m,1)) m' C u)
    (localizes : ∃ q : G, C ≤ i.range.map (MulAut.conj q).toMonoidHom ∨
      C ≤ j.range.map (MulAut.conj q).toMonoidHom) :
    ∃ q : G, let f := MulAut.conj q
             let D := C.map f.toMonoidHom
             D ≤ i.range ∧ Realizes μ m' (D.map r) ((r.subgroupMap D) ((f.subgroupMap C) u)) := by
  obtain ⟨q,hleft|hright⟩ := localizes
  · exact ⟨q⁻¹,unconjugate_le hleft,
      (hμ ▸ hr.conjugate q⁻¹).in_retract i r hri (unconjugate_le hleft)⟩
  · obtain ⟨p,hp,hu⟩ := marked_product_unique j hj m hK hmark (hr.conjugate q⁻¹) (unconjugate_le hright)
    have matchPair {D B : Subgroup G} {w : D} {v : B}
        (h : Realizes (j (m,1)) m B v) (h' : Realizes (j (m,1)) m' D w)
        (he : D = B) (hu : (w : G) = (v : G)) : False := by
      subst D
      obtain rfl : w = v := Subtype.ext hu
      exact distinct (labels_equivalent h h')
    exact (matchPair (known.conjugate p) (hr.conjugate q⁻¹) hp hu).elim

end EmbeddedSurfaces.MarkedRecognition
