import SurfaceConcordance.InsertAnnulus
/-! Descending the contraction on the closed inner ball. The moving
boundary is an actual path, common to the entire attaching sphere. -/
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

theorem Pinch.descend [CompactSpace S] [T2Space T]
    (L : C(I × (S × I),X)) (η : C(I,X)) (h : ∀ r z, z ∈ frontier P.j.source → L (r,z) = η r) :
    ∃ G : C(I × T,X), (∀ r, G (r,c.pole) = η r) ∧
      ∀ r z, z ∈ P.j.source → G (r,P.j z) = L (r,z) := by
  let g (v : I × T) := if v.2 = c.pole then η v.1 else L (v.1,P.j.symm v.2)
  have pole (r) : g (r,c.pole) = η r := by simp only [g,ite_true]
  have on (r z) (hz : z ∈ P.j.source) : g (r,P.j z) = L (r,z) := by
    have ne : P.j z ≠ c.pole := by
      have hr := P.j.map_source hz
      rwa [P.target] at hr
    simp only [g,ite_eq_right ne,P.j.left_inv hz]
  have eq (r z) (hz : z ∈ closure P.j.source) : g (r,P.sph z) = L (r,z) := by
    by_cases hm : z ∈ P.j.source
    · rw [P.same _ hm,on r _ hm]
    rw [P.pole _ hm,pole,h r z (by rw [frontier,P.j.open_source.interior_eq]; exact ⟨hz,hm⟩)]
  let M := ↥(closure P.j.source)
  let q : Unit ⊕ M → T := Sum.elim (fun _ => c.pole) (fun z => P.sph z.val)
  have cq : Continuous q := continuous_sum_dom.mpr
    ⟨continuous_const,P.sph.continuous.comp continuous_subtype_val⟩
  have sur : Function.Surjective q := by
    intro y
    by_cases a : y = c.pole
    · exact ⟨.inl (),a.symm⟩
    have hy : y ∈ P.j.target := by rw [P.target]; exact a
    have hu := P.j.map_target hy
    exact ⟨.inr ⟨_,subset_closure hu⟩,(P.same _ hu).trans (P.j.right_inv hy)⟩
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  refine ⟨⟨g,?_⟩,pole,on⟩
  apply (IsQuotientMap.of_surjective_continuous sur cq).continuous_lift_prod_right
  apply param_sum
  · simp only [q,Sum.elim_inl,pole]
    exact η.continuous.comp continuous_fst
  · exact (L.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
      (fun z => (eq _ _ z.2.property).symm)

end SurfaceConcordance.Sphere
