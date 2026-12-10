import EmbeddedSurfaces.Algebra.AmalgamCentralizer
import EmbeddedSurfaces.Algebra.CurveRecovery
import Mathlib.GroupTheory.Subgroup.Center

/-! The simultaneous meridian marking in Definition 10.7, and its
realization by the centralizer of the rim-circle generator. -/
namespace EmbeddedSurfaces.MarkedRecognition
open RimSurgery

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A meridian-marked centralizer realizes the indicated marked group if
it satisfies the five intrinsic tests in v2. The final map has domain
the genuine quotient by the intrinsic center of C. -/
structure Realizes (μ : G) (m : K) (C : Subgroup G) (u : C) : Prop where
  centralizer : ∃ x ∈ commutator G, x ≠ 1 ∧ C = Subgroup.centralizer {x}
  meridian : ∃ q : G, (u : G) = MulAut.conj q μ
  nonabelian : ∃ a b : C, ¬ Commute a b
  cyclicCenter : Nonempty (Subgroup.center C ≃* Cyclic)
  quotientMark : ∃ e : C ⧸ Subgroup.center C ≃* K, e (QuotientGroup.mk u) = m

/-- An isomorphism carries both marks and the centralizer to a realizing
pair in the target. Applying this to the inverse gives the converse. -/
theorem Realizes.map {μ : G} {m : K} {C : Subgroup G} {u : C}
    (hr : Realizes μ m C u) (f : G ≃* H) :
    Realizes (f μ) m (C.map f.toMonoidHom) ((f.subgroupMap C) u) := by
  let e := f.subgroupMap C
  obtain ⟨x,hx,hn,hC⟩ := hr.centralizer
  obtain ⟨q,hq⟩ := hr.meridian
  obtain ⟨a,b,hab⟩ := hr.nonabelian
  obtain ⟨z⟩ := hr.cyclicCenter
  obtain ⟨k,hk⟩ := hr.quotientMark
  constructor
  · refine ⟨f x,?_,fun h => hn (f.injective (h.trans f.map_one.symm)),?_⟩
    · rw [← map_commutator_of_surjective (f := f.toMonoidHom) f.surjective]
      exact ⟨x,hx,rfl⟩
    · rw [hC]
      ext y
      obtain ⟨v,rfl⟩ := f.surjective y
      rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
        Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
        commute_map_iff f.injective]
  · exact ⟨f q,by simpa [MulAut.conj_apply] using congrArg f hq⟩
  · exact ⟨e a,e b,fun h => hab ((commute_map_iff e.injective).mp h)⟩
  · exact ⟨(Subgroup.centerCongr e.symm).trans z⟩
  · refine ⟨(QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq _)).trans k,?_⟩
    change k (QuotientGroup.mk (e.symm (e u))) = m
    simpa using hk

/-- Simultaneous conjugacy uniqueness for the two marks implies
invariance of the vertex subgroup up to conjugacy under every
meridian-preserving automorphism. -/
theorem recognizes_of_unique {μ : G} {m : K} {B : Subgroup G} {v : B}
    (hr : Realizes μ m B v)
    (uniqueClass : ∀ (C : Subgroup G) (u : C), Realizes μ m C u →
      ∃ q : G, C = B.map (MulAut.conj q).toMonoidHom ∧ (u : G) = MulAut.conj q (v : G))
    (f : G ≃* G) (hμ : f μ = μ) :
    ∃ q, B.map f.toMonoidHom = B.map (MulAut.conj q).toMonoidHom := by
  obtain ⟨q,hq,_⟩ := uniqueClass _ _ (hμ ▸ hr.map f)
  exact ⟨q,hq⟩

private theorem product_center (hK : Subgroup.center K = ⊥) :
    Subgroup.center (K × Cyclic) = (MonoidHom.fst K Cyclic).ker := by
  ext x
  rw [Subgroup.center_prod, Subgroup.mem_prod, hK, Subgroup.mem_bot,
    Subgroup.center_eq_top]
  simp only [Subgroup.mem_top, and_true]
  rfl

/-- The center of any embedded product K × ℤ for centerless K is
generated in the ambient group by the image of the unit circle. -/
theorem vertex_center (j : K × Cyclic →* G) (hj : Function.Injective j)
    (hK : Subgroup.center K = ⊥) :
    CurveRecovery.vertexCenter j.range = Subgroup.zpowers (j (1,Multiplicative.ofAdd 1)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨k,z⟩,rfl⟩,hc⟩
    have hk : (k,z) ∈ Subgroup.center (K × Cyclic) := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply hj
      simpa only [map_mul] using hc (j y) ⟨_,rfl⟩
    rw [product_center hK] at hk
    obtain rfl : k = 1 := hk
    exact ⟨z.toAdd,by
      change j (1,Multiplicative.ofAdd 1) ^ z.toAdd = j (1,z)
      rw [← map_zpow]
      congr 1
      exact Prod.ext (one_zpow _) (MonoidHom.apply_mint Cyclic (MonoidHom.id Cyclic) z).symm⟩
  · rintro ⟨n,rfl⟩
    apply (CurveRecovery.vertexCenter j.range).zpow_mem
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨u,rfl⟩
    exact ((Commute.prod (Commute.one_right u.1) (Commute.all u.2 (Multiplicative.ofAdd 1))).map j).eq

/-- Intrinsic center and marked central quotient of an embedded product
vertex. The ambient centralizer, commutator and marking information enter
through the first two fields of the definition. -/
theorem product_realizes (j : K × Cyclic →* G) (hj : Function.Injective j)
    (hK : Subgroup.center K = ⊥) (hn : ∃ a b : K, ¬Commute a b) (m : K)
    (hc : j.range = Subgroup.centralizer {j (1,Multiplicative.ofAdd 1)})
    (hd : j (1,Multiplicative.ofAdd 1) ∈ commutator G) :
    Realizes (j (m,1)) m j.range (MonoidHom.ofInjective hj (m,1)) := by
  let B := K × Cyclic
  let e := MonoidHom.ofInjective hj
  let i : Cyclic →* B := MonoidHom.inr K Cyclic
  let p : B →* K := MonoidHom.fst K Cyclic
  let iz : Cyclic →* Subgroup.center B := i.codRestrict _ (fun z => by
    rw [product_center hK]
    rfl)
  have zi : Function.Bijective iz := by
    constructor
    · intro z w he
      exact congrArg (fun t : Subgroup.center B => t.val.2) he
    · rintro ⟨⟨k,z⟩,hk⟩
      rw [product_center hK] at hk
      obtain rfl : k = 1 := hk
      exact ⟨z,rfl⟩
  constructor
  · refine ⟨_,hd,?_,hc⟩
    intro he
    have he' := hj (he.trans j.map_one.symm)
    have he'' := congrArg (fun t : K × Cyclic => t.2.toAdd) he'
    exact Int.one_ne_zero he''
  · exact ⟨1,by simp [MonoidHom.ofInjective_apply]⟩
  · obtain ⟨a,b,hab⟩ := hn
    refine ⟨e (a,1),e (b,1),fun h => hab ?_⟩
    exact ((commute_map_iff e.injective).mp h).map (MonoidHom.fst K Cyclic)
  · exact ⟨(Subgroup.centerCongr e.symm).trans (MulEquiv.ofBijective iz zi).symm⟩
  · let k := (QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq _)).trans
      ((QuotientGroup.quotientMulEquivOfEq (product_center hK)).trans
      (QuotientGroup.quotientKerEquivOfSurjective p (fun k => ⟨(k,1),rfl⟩)))
    refine ⟨k,?_⟩
    change (e.symm (e (m,1))).1 = m
    rw [e.symm_apply_apply]

end EmbeddedSurfaces.MarkedRecognition
