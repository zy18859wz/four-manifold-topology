import SurfaceConcordance.SpatialCount
import SurfaceConcordance.OrderingCover

/-! The self-dual labelled part of the unordered coincidence quotient.
The underlying two-sheeted cover is the restriction of the ordering cover. -/
noncomputable section
namespace SurfaceConcordance.FamilyLocus
open Topology

variable {M Y G : Type*} {f : M → Y} [Group G] {H : Subgroup G}
  (d : OrderedDouble f → Label H) (D : Coordinate H)

/-- Membership is existence of one ordering with the specified label. -/
def locus : Set (UnorderedDouble f) := {u | ∃ q, forgetOrder q = u ∧ d q = D.val}

/-- The total space is the full preimage, not a choice of ordered representatives. -/
def restricted : (forgetOrder ⁻¹' locus d D) → locus d D :=
  (locus d D).restrictPreimage forgetOrder

theorem mem_locus_iff (swap : ∀ q, d q.swap = reverseLabel H (d q)) (q : OrderedDouble f) :
    forgetOrder q ∈ locus d D ↔ d q = D.val := by
  constructor
  · rintro ⟨a,h,ha⟩
    rcases (forgetOrder_eq_iff _ _).mp h with rfl | rfl
    · exact ha
    · rw [swap,ha,D.property.1]
  · exact fun h => ⟨q,rfl,h⟩

theorem preimage_locus (swap : ∀ q, d q.swap = reverseLabel H (d q)) :
    forgetOrder ⁻¹' locus d D = {q | d q = D.val} :=
  Set.ext (mem_locus_iff d D swap)

theorem quotient_forgetOrder [TopologicalSpace M] :
    IsQuotientMap (forgetOrder (A := f)) := isQuotientMap_quot_mk

theorem isClopen_locus [TopologicalSpace M] (swap : ∀ q, d q.swap = reverseLabel H (d q))
    (lc : IsLocallyConstant d) : IsClopen (locus d D) := by
  rw [← quotient_forgetOrder.isClopen_preimage, preimage_locus d D swap]
  exact lc.isClopen_fiber _

theorem covering_restricted [TopologicalSpace M] [T2Space M] :
    IsCoveringMap (restricted d D) :=
  OrderedDouble.isCoveringMap_forgetOrder.restrictPreimage _

theorem surjective_restricted : Function.Surjective (restricted d D) :=
  Set.restrictPreimage_surjective _ Quotient.mk_surjective

theorem quotient_restricted [TopologicalSpace M] [T2Space M] :
    IsQuotientMap (restricted d D) :=
  (covering_restricted d D).isOpenMap.isQuotientMap (covering_restricted d D).continuous
    (surjective_restricted d D)

/-- Every fiber has exactly two points, even for an arbitrary map. -/
def twoSheets (u : locus d D) : ((restricted d D) ⁻¹' {u}) ≃ Fin 2 := by
  classical
  let a := (surjective_restricted d D u).choose
  have ha : restricted d D a = u := (surjective_restricted d D u).choose_spec
  have he : forgetOrder a.val.swap = forgetOrder a.val :=
    (forgetOrder_eq_iff _ _).mpr (Or.inr rfl)
  let b : (forgetOrder ⁻¹' locus d D) := ⟨a.val.swap, by change forgetOrder a.val.swap ∈ locus d D; rw [he]; exact a.property⟩
  have hb : restricted d D b = u := (Subtype.ext he).trans ha
  let z : Fin 2 → ((restricted d D) ⁻¹' {u}) := ![⟨a,ha⟩,⟨b,hb⟩]
  have hne : z 1 ≠ z 0 := fun e => a.val.swap_ne (congrArg (fun t => t.val.val) e)
  refine (Equiv.ofBijective z ⟨?_, ?_⟩).symm
  · intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun h => (hne h.symm).elim
    · exact fun h => (hne h).elim
    · exact fun _ => rfl
  · intro q
    have hq : restricted d D q.val = u := q.property
    have h : forgetOrder a.val = forgetOrder q.val.val := congrArg Subtype.val (ha.trans hq.symm)
    rcases (forgetOrder_eq_iff _ _).mp h with h|h
    · exact ⟨0,Subtype.ext (Subtype.ext h)⟩
    · exact ⟨1,Subtype.ext (Subtype.ext h)⟩

end SurfaceConcordance.FamilyLocus
