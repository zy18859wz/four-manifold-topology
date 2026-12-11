import SurfaceConcordance.RaisedAlgebra
import SurfaceConcordance.HeightLabelCount

/-! The sum in the obstruction vector space obtained by reading the
self-dual nonidentity labels of the actual unordered raised points. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Set FamilyLocus Topology SignedTarget
open scoped Classical
variable {M X G : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    [Group G] {H : Subgroup G} (A : C(M,X × I)) (h : C(M,ℝ)) (s : Small h)
    (d : OrderedDouble A → Label H) (sw : ∀ q, d q.swap = reverseLabel H (d q))

def visibleAt : UnorderedDouble A → ObstructionVector H :=
  Quotient.lift (fun q => visible H (d q)) (by
    intro q r
    rintro (rfl|rfl)
    · rfl
    · rw [sw,visible_reverse])

theorem visibleAt_apply (u : UnorderedDouble A) (D : Coordinate H) :
    visibleAt A d sw u D = if u ∈ locus d D then 1 else 0 := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  change visible H (d q) D = if forgetOrder q ∈ locus d D then 1 else 0
  simp only [visible_apply,mem_locus_iff d D sw]

def circleEquiv : UnorderedDouble (map A h) ≃ₜ UnorderedDouble (circleMap A h) :=
  (unordered A h).trans (unorderedCircle A h s).symm

theorem circleEquiv_projection (u : UnorderedDouble (map A h)) :
    unorderedCircle A h s (circleEquiv A h s u) = unordered A h u :=
  Homeomorph.apply_symm_apply _ _

def selfDualAt (u : UnorderedDouble A) : Prop :=
  ∃ q, forgetOrder q = u ∧ reverseLabel H (d q) = d q

include sw in
theorem selfDualAt_iff (q : OrderedDouble A) :
    selfDualAt A d (forgetOrder q) ↔ reverseLabel H (d q) = d q := by
  constructor
  · rintro ⟨r,e,hr⟩
    rcases (forgetOrder_eq_iff _ _).mp e with rfl|rfl
    · exact hr
    · rw [sw,hr,hr]
  · exact fun h => ⟨q,rfl,h⟩

include sw in
theorem selfDualAt_clopen (lc : IsLocallyConstant d) : IsClopen {u | selfDualAt A d u} := by
  have eq : forgetOrder ⁻¹' {u | selfDualAt A d u} =
      d ⁻¹' {D | reverseLabel H D = D} := Set.ext (selfDualAt_iff A d sw)
  rw [← quotient_forgetOrder.isClopen_preimage,eq]
  exact ⟨⟨lc {D | reverseLabel H D = D}ᶜ⟩,lc _⟩

variable [Finite (UnorderedDouble (map A h))]

def vectorSum : ObstructionVector H :=
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  ∑ u, visibleAt A d sw (unordered A h u).val

theorem vectorSum_apply (D : Coordinate H) :
    vectorSum A h d sw D = (Nat.card (PointsAt A h s d D) : ZMod 2) := by
  let e := circleEquiv A h s
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  letI := Fintype.ofEquiv _ e.toEquiv
  let P (u : UnorderedDouble (circleMap A h)) := (unorderedCircle A h s u).val ∈ locus d D
  change (∑ u, visibleAt A d sw (unordered A h u).val) D = (Nat.card {u // P u} : ZMod 2)
  rw [Finsupp.finsetSum_apply]
  calc
    _ = ∑ u, if P u then (1:ZMod 2) else 0 := by
      apply Fintype.sum_equiv e.toEquiv
      intro u
      change _ = if (unorderedCircle A h s (circleEquiv A h s u)).val ∈ locus d D then 1 else 0
      rw [circleEquiv_projection]
      exact visibleAt_apply _ _ _ _ _
    _ = _ := by rw [Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
end SurfaceConcordance.Raised
