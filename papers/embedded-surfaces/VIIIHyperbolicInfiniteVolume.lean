import VIIIHyperbolicGeometryCore

/-! Hyperbolic covolume of an arbitrary countable-index subgroup, by summing the right-coset fundamental tiles. -/
noncomputable section
set_option linter.style.haveILetI false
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
theorem coset_sum (H : Subgroup G) (μ : Measure X) [Countable G]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [HasFundamentalDomain G X μ] :
    HasFundamentalDomain H X μ ∧ covolume H X μ = ∑' _ : G ⧸ H, covolume G X μ := by
  classical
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
  rw [measure_iUnion₀ dis measurableTile]
  simp [tile]

end EmbeddedSurfaces.Geometry.LatticeMeasure

namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open HyperbolicIndex

theorem Lattice.infinite_volume {G : Type} [Group G] (A : Lattice G) (H : Subgroup G)
    (hi : ¬H.FiniteIndex) : coVolume (A.rho.comp H.subtype) = ⊤ := by
  letI:=action A.rho
  letI:=A.countable
  letI : MeasurableConstSMul G Upper := ⟨fun g=>(A.rho g).continuous.measurable⟩
  letI : SMulInvariantMeasure G Upper hyperbolicVolume :=
    ⟨fun g _ h=>(A.preserves g).measure_preimage h.nullMeasurableSet⟩
  letI : HasFundamentalDomain G Upper hyperbolicVolume := A.hasDomain
  letI : Infinite (G ⧸ H) := not_finite_iff_infinite.mp (fun h=>hi (H.finiteIndex_iff_finite_quotient.mpr h))
  exact (LatticeMeasure.coset_sum H hyperbolicVolume).2.trans
    (ENNReal.tsum_const_eq_top_of_ne_zero A.positive.ne')

/-- Large ends of finitely generated nonsolvable infinite-volume covers.
The geometric qualifier is the density-integrated covolume. -/
def InfiniteVolumeCores : Prop :=
  ∀ (G : Type) [Group G] (A : Lattice G) (H : Subgroup G),
    Group.FG H → ¬Group.IsSolvable H → coVolume (A.rho.comp H.subtype)=⊤ →
    ∃ C : Core A H, Nonempty (BigBoundary C)

theorem big_of_volume (endCore : InfiniteVolumeCores) : BigEndCores :=
  fun G _ A H fg ns hi=>endCore G A H fg ns (A.infinite_volume H hi)

theorem index_of_ends (mostow : Mostow) (finiteCores : LatticeCores) (fg : CompactGeneration)
    (endCore : InfiniteVolumeCores) (euler : BoundaryEuler)
    (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) :
    Laws Hyperbolic knotVolume o₁ o₃ :=
  index_of_cores mostow finiteCores fg (big_of_volume endCore) euler o₁ o₃

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.LatticeMeasure.coset_sum
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.infinite_volume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.big_of_volume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.index_of_ends
