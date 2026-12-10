import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.GroupTheory.Index

/-! A right transversal joins translates of a fundamental region into a
region for a subgroup. Left coset representatives are inverted to obtain
the right transversal, so the argument also covers nonnormal subgroups. -/
noncomputable section
open Set Function MeasureTheory
open scoped Pointwise ENNReal
namespace EmbeddedSurfaces.Geometry.LatticeMeasure
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

private theorem distinct (H : Subgroup G) {a b : H} (ne : a≠b) (q p : G ⧸ H) :
    (a:G)*q.out⁻¹ ≠ (b:G)*p.out⁻¹ := by
  intro h
  have inv := congrArg Inv.inv h
  simp only [mul_inv_rev,inv_inv] at inv
  have classes := congrArg (fun x:G => (QuotientGroup.mk x : G ⧸ H)) inv
  rw [QuotientGroup.mk_mul_of_mem _ (H.inv_mem a.property),
    QuotientGroup.mk_mul_of_mem _ (H.inv_mem b.property),
    QuotientGroup.out_eq',QuotientGroup.out_eq'] at classes
  subst p
  exact ne (Subtype.ext (mul_right_cancel h))

/-- A fundamental domain for the subgroup and its actual measure. -/
theorem finite_index (H : Subgroup G) [H.FiniteIndex] (μ : Measure X) [Countable G]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [HasFundamentalDomain G X μ] :
    HasFundamentalDomain H X μ ∧ covolume H X μ = (H.index : ℝ≥0∞) * covolume G X μ := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  obtain ⟨s,hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G:=G) (α:=X) (ν:=μ)
  let tile (q : G ⧸ H) : Set X := q.out⁻¹ • s
  let U := ⋃ q,tile q
  have measurableTile (q : G ⧸ H) : NullMeasurableSet (tile q) μ := by
    change NullMeasurableSet (q.out⁻¹ • s) μ
    rw [←preimage_smul]
    exact hs.nullMeasurableSet.preimage (measurePreserving_smul q.out μ).quasiMeasurePreserving
  have fd : IsFundamentalDomain H U μ := by
    refine ⟨NullMeasurableSet.iUnion measurableTile,?_,?_⟩
    · filter_upwards [hs.ae_covers] with x hx
      obtain ⟨g,hg⟩:=hx
      let q : G ⧸ H := QuotientGroup.mk g
      let h : H := ⟨q.out⁻¹*g,QuotientGroup.eq.mp q.out_eq'⟩
      refine ⟨h,mem_iUnion.mpr ⟨q,?_⟩⟩
      change (q.out⁻¹*g) • x ∈ q.out⁻¹ • s
      rw [mul_smul]
      exact smul_mem_smul_set hg
    · intro a b ne
      change AEDisjoint μ ((a:G) • ⋃ q,tile q) ((b:G) • ⋃ q,tile q)
      simp only [smul_set_iUnion,AEDisjoint.iUnion_left_iff,AEDisjoint.iUnion_right_iff]
      intro q p
      simpa only [tile,←mul_smul] using hs.aedisjoint (distinct H ne p q)
  have dis : Pairwise (AEDisjoint μ on tile) := by
    intro q p ne
    apply hs.aedisjoint
    intro eqn
    exact ne (q.out_eq'.symm.trans ((congrArg (fun g:G=>(QuotientGroup.mk g : G ⧸ H)) (inv_injective eqn)).trans p.out_eq'))
  refine ⟨fd.hasFundamentalDomain μ,?_⟩
  rw [fd.covolume_eq_volume,hs.covolume_eq_volume]
  change μ (⋃ q,tile q)=_
  rw [measure_iUnion₀ dis measurableTile,tsum_fintype]
  simp only [tile,measure_smul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end EmbeddedSurfaces.Geometry.LatticeMeasure
#print axioms EmbeddedSurfaces.Geometry.LatticeMeasure.finite_index
