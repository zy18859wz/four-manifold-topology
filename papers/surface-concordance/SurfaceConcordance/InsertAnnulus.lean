import SurfaceConcordance.InsertRelative

/-! Parametrized surgery on an annulus. The two radial disks and the
middle joining path live in a solid tube. We work after spatial projection,
so no transversality of that projection is required. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric Concat
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c)

abbrev Direction := ↥(Metric.sphere (0 : Euc 3) 1)

/-- An actual embedded S² × I in the cylinder, separating the patches at
the middle S². The frontier clauses concern the *source* of the surgery. -/
structure Annulus where
  ann : C(I × Direction,S × I)
  inj : Function.Injective ann
  ends : ∀ z, (ann z).2 ≠ 0 ∧ (ann z).2 ≠ 1
  edge : ∀ z, ann z ∈ frontier (range ann) → z.1 = 0 ∨ z.1 = 1
  out : ∀ t u, ann (low t,u) ∉ P.j.source
  inside : ∀ t u, t ≠ 0 → ann (high t,u) ∈ P.j.source
  seam : ∀ z ∈ frontier P.j.source, ∃ u, ann (high 0,u) = z

theorem param_sum {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {h : I × (M ⊕ N) → X} (left : Continuous fun z : I × M => h (z.1,.inl z.2))
    (right : Continuous fun z : I × N => h (z.1,.inr z.2)) : Continuous h := by
  let e : I × (M ⊕ N) ≃ₜ (I × M) ⊕ (I × N) := Homeomorph.prodSumDistrib
  have hh : Continuous (h ∘ e.symm) := continuous_sum_dom.mpr ⟨left,right⟩
  simpa only [Function.comp_assoc,Homeomorph.symm_comp_self,Function.comp_id] using hh.comp e.continuous

variable {P} (J : Annulus P)

theorem Annulus.extend [CompactSpace S] [T2Space S] (B : C(S × I,X))
    (H : C(I × I × Direction,X))
    (matchEnds : ∀ r z, z.1 = 0 ∨ z.1 = 1 → H (r,z) = B (J.ann z)) :
    ∃ L : C(I × (S × I),X), (∀ r z, L (r,J.ann z) = H (r,z)) ∧
      ∀ r z, z ∉ range J.ann → L (r,z) = B z := by
  let K := (interior (range J.ann))ᶜ
  have cl : IsClosed K := isOpen_interior.isClosed_compl
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp cl.isCompact
  let _ : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q : (I × Direction) ⊕ K → S × I := Sum.elim J.ann Subtype.val
  have cq : Continuous q := continuous_sum_dom.mpr ⟨J.ann.continuous,continuous_subtype_val⟩
  have sur : Function.Surjective q := by
    intro z
    by_cases h : z ∈ range J.ann
    · obtain ⟨v,rfl⟩ := h
      exact ⟨.inl v,rfl⟩
    · exact ⟨.inr ⟨z,fun u => h (interior_subset u)⟩,rfl⟩
  let L (v : I × (S × I)) := if h : v.2 ∈ range J.ann then H (v.1,h.choose) else B v.2
  have on (r z) : L (r,J.ann z) = H (r,z) := by
    have h := mem_range_self (f:=J.ann) z
    simp only [L,dite_eq_left h,J.inj h.choose_spec]
  have off (r) (z : K) : L (r,z.val) = B z.val := by
    by_cases h : z.val ∈ range J.ann
    · obtain ⟨u,hu⟩ := h
      have m : J.ann u ∈ frontier (range J.ann) :=
        ⟨subset_closure (mem_range_self u),by rw [hu]; exact z.property⟩
      rw [← hu,on,matchEnds r _ (J.edge u m)]
    · simp only [L,dite_eq_right h]
  refine ⟨⟨L,?_⟩,on,fun r z h => by change L (r,z) = B z; simp only [L,dite_eq_right h]⟩
  apply (IsQuotientMap.of_surjective_continuous sur cq).continuous_lift_prod_right
  apply param_sum
  · simp only [q,Sum.elim_inl,on]
    exact H.continuous
  · simp only [q,Sum.elim_inr,off]
    exact B.continuous.comp (continuous_subtype_val.comp continuous_snd)

end SurfaceConcordance.Sphere
