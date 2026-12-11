import SurfaceConcordance.FamilyParityEnds
import SurfaceConcordance.FamilyLocusCharts

/-! Apply the ordinary mod-2 boundary theorem to the unordered family
double locus for every actual spatial double-coset label. -/
noncomputable section
namespace SurfaceConcordance.FamilyParity
open CircleCount FamilyLocus
open scoped Classical
universe u

section Endpoints
variable {M : Type u} {Y G : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [Group G] {H : Subgroup G} (A : C(I × M,Y))
    (d : OrderedDouble (total A) → Label H) (D : Coordinate H)
    (c₀ : CirclesOn A d D 0) (c₁ : CirclesOn A d D 1)

private theorem distinct_ends
    (i : LabelComponents (sliceLabel A d 0) D) (j : LabelComponents (sliceLabel A d 1) D)
    (x y : Round) : boundaryCurve A d D 0 c₀ i x ≠ boundaryCurve A d D 1 c₁ j y := by
  intro he
  have h := congrArg (fun u : locus d D => parameter A u.val) he
  simp only [parameter_curve] at h
  exact zero_ne_one h

include c₀ c₁ in
/-- The complete boundary is parametrized bijectively by the union of the
two actual endpoint component sets, irrespective of connectedness upstairs. -/
theorem boundary_coordinates_equal [T2Space M]
    (fund : SurfaceFundamentalClass.{u,u})
    [CompactSpace (locus d D)]
    (man : SurfaceBoundary (locus d D) {u | parameter A u.val = 0 ∨ parameter A u.val = 1})
    (sw : ∀ q, d q.swap = reverseLabel H (d q)) (lc : IsLocallyConstant d)
    [Finite (LabelComponents (sliceLabel A d 0) D)] [Finite (LabelComponents (sliceLabel A d 1) D)]
    [Finite (Crossed (slice A 0) H (sliceLabel A d 0))]
    [Finite (Crossed (slice A 1) H (sliceLabel A d 1))] :
    genericVector (sliceLabel A d 0) D = genericVector (sliceLabel A d 1) D := by
  let K₀ := LabelComponents (sliceLabel A d 0) D
  let K₁ := LabelComponents (sliceLabel A d 1) D
  letI := Fintype.ofFinite K₀
  letI := Fintype.ofFinite K₁
  let c : K₀ ⊕ K₁ → C(Round,locus d D) :=
    Sum.elim (boundaryCurve A d D 0 c₀) (boundaryCurve A d D 1 c₁)
  have hinj : Function.Injective (fun z : (K₀ ⊕ K₁) × Round => c z.1 z.2) := by
    rintro ⟨i|i,x⟩ ⟨j|j,y⟩ h
    · have e := curve_injective A d D 0 c₀ (a₁ := (i,x)) (a₂ := (j,y)) h
      exact congrArg (fun t : K₀ × Round => ((Sum.inl t.1 : K₀ ⊕ K₁),t.2)) e
    · exact (distinct_ends A d D c₀ c₁ i j x y h).elim
    · exact (distinct_ends A d D c₀ c₁ j i y x h.symm).elim
    · have e := curve_injective A d D 1 c₁ (a₁ := (i,x)) (a₂ := (j,y)) h
      exact congrArg (fun t : K₁ × Round => ((Sum.inr t.1 : K₀ ⊕ K₁),t.2)) e
  have hexh (u : locus d D) :
      (parameter A u.val = 0 ∨ parameter A u.val = 1) ↔ ∃ i x, c i x = u := by
    constructor
    · rintro (h|h)
      · obtain ⟨i,x,hx⟩ := curve_exhaustive A d D 0 c₀ sw lc u h
        exact ⟨Sum.inl i,x,hx⟩
      · obtain ⟨i,x,hx⟩ := curve_exhaustive A d D 1 c₁ sw lc u h
        exact ⟨Sum.inr i,x,hx⟩
    · rintro ⟨i|i,x,rfl⟩
      · exact Or.inl (parameter_curve A d D 0 c₀ i x)
      · exact Or.inr (parameter_curve A d D 1 c₁ i x)
  have hzero := boundary_sum_zero (covering_restricted d D) (twoSheets d D)
    fund _ man _ c hinj hexh
  rw [Fintype.sum_sum_type] at hzero
  simp only [c,Sum.elim_inl,Sum.elim_inr] at hzero
  rw [← sum_restriction A d D 0 c₀, ← sum_restriction A d D 1 c₁]
  exact add_right_cancel (hzero.trans (ZModModule.add_self _).symm)

end Endpoints

/-- Equality of genuine parity vectors at the ends of a joint family
of tracks and compatible spatial lifts. The geometric regularity
assumptions are the circularity of the labelled endpoint components
and ordinary half-plane charts on the unequal-lift coincidences, with
boundary exactly at parameters zero and one. No parametrization of this
boundary, ordering-cover equivalence, or parity assertion is assumed. -/
theorem qGeneric_eq (fund : SurfaceFundamentalClass.{u,u})
    {M : Type u} {X E : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace E] [PathConnectedSpace E] [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] (p : C(E,X)) (v : E) (hc : IsCoveringMap (p : E → X))
    (A : C(I × M, X × I)) (L : C(I × M, E)) (hL : ∀ z, p (L z) = (A z).1)
    [LocallyConnectedSpace (SpatialCount.Different (slice A 0) (slice L 0))]
    [LocallyConnectedSpace (SpatialCount.Different (slice A 1) (slice L 1))]
    (man : SurfaceBoundary (different A L) {z | z.val.1 = 0 ∨ z.val.1 = 1})
    (c₀ : ∀ D, CirclesOn A (familyLabel p v A L hL) D 0)
    (c₁ : ∀ D, CirclesOn A (familyLabel p v A L hL) D 1) :
    SpatialCount.qGeneric p v (slice A 0) (slice L 0) (fun x => hL (0,x)) hc =
    SpatialCount.qGeneric p v (slice A 1) (slice L 1) (fun x => hL (1,x)) hc := by
  apply Finsupp.ext
  intro D
  letI := compact_family_locus p v A L hL D hc
  letI : Finite (Crossed (slice A 0) (pointedSubgroup p v) (sliceLabel A (familyLabel p v A L hL) 0)) :=
    SpatialCount.finite_crossed p v (slice A 0) (slice L 0) (fun x => hL (0,x)) hc
  letI : Finite (Crossed (slice A 1) (pointedSubgroup p v) (sliceLabel A (familyLabel p v A L hL) 1)) :=
    SpatialCount.finite_crossed p v (slice A 1) (slice L 1) (fun x => hL (1,x)) hc
  letI : Finite (LabelComponents (sliceLabel A (familyLabel p v A L hL) 0) D) :=
    finite_labelComponents p v (slice A 0) (slice L 0) (fun x => hL (0,x)) hc D
  letI : Finite (LabelComponents (sliceLabel A (familyLabel p v A L hL) 1) D) :=
    finite_labelComponents p v (slice A 1) (slice L 1) (fun x => hL (1,x)) hc D
  exact boundary_coordinates_equal A (familyLabel p v A L hL) D (c₀ D) (c₁ D) fund
    (family_surface p v A L hL D hc man) (familyLabel_swap p v A L hL) (familyLabel_lc p v A L hL hc)

end SurfaceConcordance.FamilyParity
