import SurfaceConcordance.FamilyParityCover
import SurfaceConcordance.FamilyLocus

/-! Reindex the actual coordinate count by *all* boundary circles carrying
one self-dual label, weighting connected ordering restrictions by one. -/
noncomputable section
namespace SurfaceConcordance.FamilyParity
open CircleCount FamilyLocus
open scoped Classical

variable {M Q G : Type*} [TopologicalSpace M] {f : M → Q} [Group G] {H : Subgroup G}
    (d : OrderedDouble f → Label H) (D : Coordinate H)

def LabelComponents := {k : ConnectedComponents (UnorderedDouble f) //
  ∀ q ∈ orderedOver k, d q = D.val}

theorem exists_pair (k : ConnectedComponents (UnorderedDouble f)) :
    ∃ q, q ∈ orderedOver k := by
  obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  exact ⟨q,rfl⟩

def crossedEquiv (circles : ∀ k : LabelComponents d D, Nonempty (componentSet k.val ≃ₜ Round)) :
    {k : Crossed f H d // k.val.2 = D} ≃
      {k : LabelComponents d D // IsConnected (orderedOver k.val)} where
  toFun k := ⟨⟨k.val.val.1,fun q hq => (k.val.property.2.2 q hq).trans (congrArg Subtype.val k.property)⟩,
    k.val.property.2.1⟩
  invFun k := ⟨⟨(k.val.val,D),circles k.val,k.property,k.val.property⟩,rfl⟩
  left_inv k := Subtype.ext (component_injective rfl)
  right_inv _ := rfl

theorem coordinate_as_sum [Finite (Crossed f H d)] [Fintype (LabelComponents d D)]
    (circles : ∀ k : LabelComponents d D, Nonempty (componentSet k.val ≃ₜ Round)) :
    genericVector d D =
    ∑ k : LabelComponents d D, if IsConnected (orderedOver k.val) then 1 else 0 := by
  rw [genericVector_apply, Nat.card_congr (crossedEquiv d D circles), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_boole]

theorem labelled_subset (k : LabelComponents d D) : componentSet k.val ⊆ locus d D := by
  intro u hu
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  exact ⟨q,rfl,k.property q hu⟩

theorem covers_locus (swap : ∀ q, d q.swap = reverseLabel H (d q)) (lc : IsLocallyConstant d)
    (u : locus d D) : ∃ k : LabelComponents d D, u.val ∈ componentSet k.val := by
  refine ⟨⟨ConnectedComponents.mk u.val,?_⟩,rfl⟩
  intro q hq
  exact (mem_locus_iff d D swap q).mp <| (isClopen_locus d D swap lc).connectedComponent_subset
    u.property ((ConnectedComponents.coe_eq_coe').mp hq)

/-- A generic representative has finite label-component sets already under
the same local connectedness assumption used by the finite crossed count. -/
theorem finite_labelComponents {X E : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace E] [PathConnectedSpace E] [CompactSpace M]
    (p : C(E,X)) (v : E) (A : C(M,X × I)) (L : C(M,E)) (hL : ∀ z, p (L z) = (A z).1)
    (hc : IsCoveringMap (p : E → X)) [LocallyConnectedSpace (SpatialCount.Different A L)]
    (c : Coordinate (pointedSubgroup p v)) :
    Finite (LabelComponents (SpatialCount.mapLabel p v A L hL) c) := by
  let K := LabelComponents (SpatialCount.mapLabel p v A L hL) c
  have : CompactSpace (SpatialCount.Different A L) :=
    isCompact_iff_compactSpace.mp (SpatialCount.isClosed_different p A L hL hc).isCompact
  have witness (k : K) : ∃ x : SpatialCount.Different A L,
      ConnectedComponents.mk (SpatialCount.toUnordered A L x) = k.val := by
    obtain ⟨q,hq⟩ := exists_pair k.val
    have ne : L q.val.1 ≠ L q.val.2 := by
      intro eq
      have iden := (fiberPairLabel_identity_iff p v hc (SpatialCount.spatialEq p A L hL q)).mpr eq
      exact c.property.2 ((k.property q hq).symm.trans iden)
    exact ⟨⟨q.val,q.property.2,ne⟩,hq⟩
  choose w hw using witness
  apply Finite.of_injective (fun k : K => ConnectedComponents.mk (w k))
  intro k k' h
  exact Subtype.ext <| (hw k).symm.trans
    ((congrArg (SpatialCount.continuous_toUnordered A L).connectedComponentsMap h).trans (hw k'))

/-- One parametrized boundary component inside the original (unrestricted)
unordered locus. -/
def trace (circles : ∀ k : LabelComponents d D, Nonempty (componentSet k.val ≃ₜ Round))
    (k : LabelComponents d D) : C(Round,UnorderedDouble f) :=
  ⟨fun x => ((circles k).some.symm x).val, continuous_subtype_val.comp (circles k).some.symm.continuous⟩

variable (circles : ∀ k : LabelComponents d D, Nonempty (componentSet k.val ≃ₜ Round))

theorem trace_range (k : LabelComponents d D) : Set.range (trace d D circles k) = componentSet k.val := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ((circles k).some.symm x).property
  · intro hu
    exact ⟨(circles k).some ⟨u,hu⟩,congrArg Subtype.val ((circles k).some.symm_apply_apply ⟨u,hu⟩)⟩

theorem trace_injective : Function.Injective (fun z : LabelComponents d D × Round =>
    trace d D circles z.1 z.2) := by
  rintro ⟨k,x⟩ ⟨l,y⟩ h
  have hx : ConnectedComponents.mk (trace d D circles k x) = k.val := ((circles k).some.symm x).property
  have hy : ConnectedComponents.mk (trace d D circles l y) = l.val := ((circles l).some.symm y).property
  have e : k = l := Subtype.ext (hx.symm.trans ((congrArg ConnectedComponents.mk h).trans hy))
  subst l
  exact Prod.ext rfl ((circles k).some.symm.injective (Subtype.ext h))

end SurfaceConcordance.FamilyParity
