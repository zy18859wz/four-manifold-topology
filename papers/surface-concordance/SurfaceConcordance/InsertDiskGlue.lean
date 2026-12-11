import SurfaceConcordance.InsertDiskChart

/-! The relative coaction is independent of the cubical representative.
The sphere of an actual modification is obtained by quotient descent. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Geometric Topology Set
open scoped Classical Manifold ContDiff
set_option maxHeartbeats 650000
variable {T : Type} [TopologicalSpace T] [T2Space T] (c : Chart T)
    {X : Type*} [TopologicalSpace X] {x : X}

theorem based_homotopy (a b : C(T,X)) (ha : a c.pole = x) (hb : b c.pole = x)
    (eq : atPole c a ha = atPole c b hb) :
    a.HomotopicRel b {c.pole} := by
  let Q := IsQuotientMap.of_surjective_continuous c.onto c.param.continuous
  let q := Function.surjInv c.onto
  have rq : Function.RightInverse q c.param := Function.rightInverse_surjInv c.onto
  let u : GenLoop (Fin 3) X x :=
    ⟨a.comp c.param,fun z hz => (congrArg a ((c.boundary z).mpr hz)).trans ha⟩
  let v : GenLoop (Fin 3) X x :=
    ⟨b.comp c.param,fun z hz => (congrArg b ((c.boundary z).mpr hz)).trans hb⟩
  have uv : @Quotient.mk _ (GenLoop.Homotopic.setoid (Fin 3) x) u = ⟦v⟧ :=
    congrArg Additive.toMul eq
  obtain ⟨H⟩ : u.val.HomotopicRel v.val (Cube.boundary (Fin 3)) := Quotient.exact uv
  let f (p : I × T) := H (p.1,q p.2)
  have atPoleValue (t : I) (z : Box) (hz : c.param z = c.pole) : H (t,z) = x :=
    (H.eq_fst t ((c.boundary z).mp hz)).trans (u.property z ((c.boundary z).mp hz))
  have lift : ∀ t z, f (t,c.param z) = H (t,z) := by
    intro t z
    by_cases h : c.param z = c.pole
    · exact (atPoleValue t _ ((rq _).trans h)).trans (atPoleValue t z h).symm
    have l := c.interior (mt (c.boundary _).mpr (fun e => h ((rq _).symm.trans e)))
      (mt (c.boundary z).mpr h) (rq (c.param z))
    simp only [f,l]
  refine ⟨{ toFun := f
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply Q.continuous_lift_prod_right
    simp only [lift]
    exact H.continuous
  · intro y
    obtain ⟨z,rfl⟩ := c.onto y
    exact (lift 0 z).trans (H.apply_zero z)
  · intro y
    obtain ⟨z,rfl⟩ := c.onto y
    exact (lift 1 z).trans (H.apply_one z)
  · intro t y hy
    change y = c.pole at hy
    subst y
    exact (atPoleValue t (q c.pole) (rq _)).trans ha.symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [ChartedSpace (Euc 3) T] {c} (P : Pinch S c) (A : C(S × I,X))

theorem Pinch.glue_rel (a b : C(T,X)) (ha : a c.pole = A P.x) (hb : b c.pole = A P.x)
    (eq : atPole c a ha = atPole c b hb) :
    (P.glue A a ha).HomotopicRel (P.glue A b hb) P.j.sourceᶜ := by
  obtain ⟨H⟩ := based_homotopy c a b ha hb eq
  let h (v : I × (S × I)) := if v.2 ∈ P.j.source then H (v.1,P.sph v.2) else A (P.d v.2)
  refine ⟨{ toFun := h
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply Continuous.if _ (H.continuous.comp (continuous_fst.prodMk
      (P.sph.continuous.comp continuous_snd))) (A.continuous.comp (P.d.continuous.comp continuous_snd))
    intro v hv
    have hu := (continuous_snd : Continuous (Prod.snd : I × (S × I) → _)).frontier_preimage_subset P.j.source hv
    change v.2 ∈ frontier P.j.source at hu
    rw [frontier,P.j.open_source.interior_eq] at hu
    dsimp
    rw [P.pole _ hu.2,H.eq_fst _ (Set.mem_singleton _),ha,(P.collapse _).mpr hu.1]
  · intro u
    simp [h,Pinch.glue]
  · intro u
    simp [h,Pinch.glue]
  · intro t u hu
    simp [h,Pinch.glue,show u ∉ P.j.source from hu]

theorem Pinch.glue_factor [CompactSpace S] (B : C(S × I,X))
    (out : ∀ u, u ∉ P.j.source → B u = A (P.d u)) :
    ∃ a : C(T,X), ∃ ha : a c.pole = A P.x, B = P.glue A a ha := by
  let f (y : T) := if y = c.pole then A P.x else B (P.j.symm y)
  have rel (u : S × I) (hu : u ∈ closure P.j.source) : f (P.sph u) = B u := by
    by_cases h : u ∈ P.j.source
    · have ne : P.j u ≠ c.pole := by
        have hr := P.j.map_source h
        rwa [P.target] at hr
      rw [P.same _ h]
      simp only [f,ite_eq_right ne,P.j.left_inv h]
    · rw [out _ h,(P.collapse _).mpr hu,P.pole _ h]
      simp [f]
  let z : Unit ⊕ ↥(closure P.j.source) → T := Sum.elim (fun _ => c.pole) (fun u => P.sph u.val)
  have ce : Continuous z := continuous_sum_dom.mpr
    ⟨continuous_const,P.sph.continuous.comp continuous_subtype_val⟩
  have su : Function.Surjective z := by
    intro y
    by_cases h : y = c.pole
    · exact ⟨.inl (),h.symm⟩
    have hy : y ∈ P.j.target := by rw [P.target]; exact h
    have hu := P.j.map_target hy
    exact ⟨.inr ⟨P.j.symm y,subset_closure hu⟩,(P.same _ hu).trans (P.j.right_inv hy)⟩
  let _ : CompactSpace (closure P.j.source) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have cf : Continuous f := by
    rw [(IsQuotientMap.of_surjective_continuous su ce).continuous_iff]
    refine continuous_sum_dom.mpr ⟨show Continuous (fun _ : Unit => f c.pole) from continuous_const,?_⟩
    exact (B.continuous.comp continuous_subtype_val).congr fun u => (rel u.val u.property).symm
  refine ⟨⟨f,cf⟩,by simp [f],?_⟩
  apply ContinuousMap.ext
  intro u
  change B u = if u ∈ P.j.source then f (P.sph u) else A (P.d u)
  split_ifs with h
  · exact (rel u (subset_closure h)).symm
  · exact out u h

end SurfaceConcordance.Sphere
