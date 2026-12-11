import SurfaceConcordance.FamilyLocusSpatial
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Tactic.NormNum

/-! The extra height in Section 3. The order of coordinates in the raised
map is space, height, time. All quotient topologies are the ones inherited
from the actual ordered pairs. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Set Topology
variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (A : C(M,X × I)) (h : C(M,ℝ))

def map : C(M,(X × ℝ) × I) :=
  ⟨fun x => (((A x).1,h x),(A x).2),
    (A.continuous.fst.prodMk h.continuous).prodMk A.continuous.snd⟩

def circleMap : C(M,(X × AddCircle (1:ℝ)) × I) :=
  ⟨fun x => (((A x).1,h x),(A x).2),
    (A.continuous.fst.prodMk ((AddCircle.isCoveringMap_coe (1:ℝ)).continuous.comp h.continuous)).prodMk
      A.continuous.snd⟩

def delta (q : OrderedDouble A) : ℝ := h q.val.1 - h q.val.2
def zeroes : Set (OrderedDouble A) := {q | delta A h q = 0}

theorem continuous_delta : Continuous (delta A h) :=
  (h.continuous.comp (continuous_fst.comp continuous_subtype_val)).sub
    (h.continuous.comp (continuous_snd.comp continuous_subtype_val))

theorem delta_swap (q : OrderedDouble A) : delta A h q.swap = -delta A h q :=
  (neg_sub _ _).symm

theorem closed_zeroes : IsClosed (zeroes A h) :=
  isClosed_eq (continuous_delta A h) continuous_const

theorem map_eq (x y : M) : map A h x = map A h y ↔ A x = A y ∧ h x = h y := by
  simp only [map,ContinuousMap.coe_mk,Prod.ext_iff]
  exact ⟨fun w => ⟨⟨w.1.1,w.2⟩,w.1.2⟩,fun w => ⟨⟨w.1.1,w.2⟩,w.1.2⟩⟩

def Small : Prop := ∀ x, h x ∈ Ioo (-(1:ℝ)/2) (1/2)

theorem small_inj (s : Small h) {x y : M}
    (e : (h x : AddCircle (1:ℝ)) = (h y : AddCircle (1:ℝ))) : h x = h y := by
  have mem (z : M) : h z ∈ Ico (-(1:ℝ)/2) (-1/2 + 1) :=
    ⟨(s z).1.le,by rw [show -(1:ℝ)/2 + 1 = 1/2 by norm_num]; exact (s z).2⟩
  exact AddCircle.injOn_coe_Ico (1:ℝ) _ (mem x) (mem y) e

theorem circleMap_eq (s : Small h) (x y : M) :
    circleMap A h x = circleMap A h y ↔ A x = A y ∧ h x = h y := by
  simp only [circleMap,ContinuousMap.coe_mk,Prod.ext_iff]
  exact ⟨fun w => ⟨⟨w.1.1,w.2⟩,small_inj h s w.1.2⟩,
    fun w => ⟨⟨w.1.1,congrArg _ w.2⟩,w.1.2⟩⟩

section General
variable {Y : Type*} (B : M → Y) (eq : ∀ x y, B x = B y ↔ A x = A y ∧ h x = h y)

def project (q : OrderedDouble B) : OrderedDouble A :=
  ⟨q.val,q.property.1,((eq _ _).mp q.property.2).1⟩

theorem project_swap (q : OrderedDouble B) :
    project A h B eq q.swap = (project A h B eq q).swap := rfl

theorem project_embedding : IsEmbedding (project A h B eq) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal

theorem project_range : range (project A h B eq) = zeroes A h := by
  ext q
  constructor
  · rintro ⟨r,rfl⟩
    exact sub_eq_zero.mpr (((eq _ _).mp r.property.2).2)
  · intro z
    exact ⟨⟨q.val,q.property.1,(eq _ _).mpr ⟨q.property.2,sub_eq_zero.mp z⟩⟩,rfl⟩

def orderedEquiv : OrderedDouble B ≃ₜ zeroes A h :=
  (project_embedding A h B eq).toHomeomorph.trans (Homeomorph.setCongr (project_range A h B eq))

def projectUnordered : UnorderedDouble B → UnorderedDouble A :=
  Quotient.map (project A h B eq) (by
    intro q r
    rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl)

theorem projectUnordered_injective : Function.Injective (projectUnordered A h B eq) := by
  intro u w
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  obtain ⟨r,rfl⟩ := Quotient.exists_rep w
  have inj := (project_embedding A h B eq).injective
  exact fun e => (forgetOrder_eq_iff q r).mpr
    (((forgetOrder_eq_iff (project A h B eq q) (project A h B eq r)).mp e).imp
      (fun v => inj v) (fun v => inj v))

theorem projectUnordered_range :
    range (projectUnordered A h B eq) = forgetOrder '' zeroes A h := by
  rw [← project_range A h B eq]
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨q,rfl⟩ := Quotient.exists_rep v
    exact ⟨_,⟨q,rfl⟩,rfl⟩
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨forgetOrder q,rfl⟩

theorem projectUnordered_embedding [T2Space M] : IsEmbedding (projectUnordered A h B eq) := by
  apply isEmbedding_of_isOpenQuotientMap_of_isInducing (project A h B eq) _
    (forgetOrder (A:=B)) (forgetOrder (A:=A)) rfl (project_embedding A h B eq).isInducing
    FamilyLocus.quotient_forgetOrder
    ⟨Quotient.mk_surjective,FamilyLocus.quotient_forgetOrder.continuous,
     OrderedDouble.isCoveringMap_forgetOrder.isOpenMap⟩ (projectUnordered_injective A h B eq)
  rintro q ⟨_,⟨r,rfl⟩,e⟩
  rcases (forgetOrder_eq_iff _ _).mp e with hq|hq
  · exact ⟨r,hq⟩
  · exact ⟨r.swap,hq⟩

def unorderedEquiv [T2Space M] : UnorderedDouble B ≃ₜ (forgetOrder '' zeroes A h) :=
  (projectUnordered_embedding A h B eq).toHomeomorph.trans
    (Homeomorph.setCongr (projectUnordered_range A h B eq))

theorem commutes [T2Space M] (q : OrderedDouble B) :
    (unorderedEquiv A h B eq (forgetOrder q)).val = forgetOrder (orderedEquiv A h B eq q).val := rfl

end General

abbrev ordered := orderedEquiv A h (map A h) (map_eq A h)
abbrev unordered [T2Space M] := unorderedEquiv A h (map A h) (map_eq A h)
abbrev orderedCircle (s : Small h) := orderedEquiv A h (circleMap A h) (circleMap_eq A h s)
abbrev unorderedCircle [T2Space M] (s : Small h) :=
  unorderedEquiv A h (circleMap A h) (circleMap_eq A h s)

theorem saturated : forgetOrder ⁻¹' (forgetOrder '' zeroes A h) = zeroes A h := by
  ext q
  constructor
  · rintro ⟨r,hr,e⟩
    rcases (forgetOrder_eq_iff _ _).mp e with rfl|rfl
    · exact hr
    · change delta A h r.swap = 0
      rw [delta_swap,show delta A h r = 0 from hr,neg_zero]
  · intro z
    exact ⟨q,z,rfl⟩

theorem circle_ordering [T2Space M] (s : Small h) (q : OrderedDouble (circleMap A h)) :
    (unorderedCircle A h s (forgetOrder q)).val = forgetOrder (orderedCircle A h s q).val ∧
    (orderedCircle A h s q.swap).val = (orderedCircle A h s q).val.swap := ⟨rfl,rfl⟩

end SurfaceConcordance.Raised
