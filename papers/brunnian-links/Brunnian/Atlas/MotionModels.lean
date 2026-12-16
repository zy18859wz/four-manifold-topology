module

public import Brunnian.Atlas.MotionPairs
public import Brunnian.Atlas.Boundary

/-!
# Marked pairs and isotopies in any realization

All marked sets pass through the same identification of the entire
manifold. The comparison applies equally to a fixed subset, a family
of labelled components and an unlabelled union.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function Topology

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {ι κ : Type} {f : E → F} {a : V → V}

def marks (L : ι → Set E) (i : ι) : Region := P.point '' L i

theorem marks_subset (L : ι → Set E) (i : ι) : P.marks L i ⊆ P.body.pts := by
  rintro _ ⟨x,_,rfl⟩
  exact P.mem x

theorem marks_union (L : ι → Set E) :
    (⋃ i, P.marks L i) = P.point '' ⋃ i, L i := image_iUnion.symm

theorem mark_iff (h : ∀ x, a (P.point x) = Q.point (f x)) (S : Set E) (T : Set F) :
    f '' S = T ↔ a '' (P.point '' S) = Q.point '' T := by
  rw [P.image_eq Q (fun x _ => h x)]
  exact Q.inj.image_injective.eq_iff.symm

theorem mark_union_iff (h : ∀ x, a (P.point x) = Q.point (f x))
    (L : ι → Set E) (K : κ → Set F) :
    f '' (⋃ i, L i) = (⋃ j, K j) ↔ a '' (⋃ i, P.marks L i) = ⋃ j, Q.marks K j := by
  rw [P.marks_union,Q.marks_union]
  exact P.mark_iff Q h _ _

theorem recover_map (ha : MapsTo a P.body.pts Q.body.pts) :
    ∃ f : E → F, ∀ x, a (P.point x) = Q.point (f x) := by
  have ex (x : E) : ∃ y, a (P.point x) = Q.point y := by
    obtain ⟨y,_,hy⟩ := Q.full.ge (ha (P.mem x))
    exact ⟨y,hy.symm⟩
  choose f hf using ex
  exact ⟨f,hf⟩

theorem continuous_iff (h : ∀ x, a (P.point x) = Q.point (f x)) :
    Continuous f ↔ ContinuousOn a P.body.pts := by
  rw [← P.full,P.embedding.isInducing.continuousOn_image_iff,continuousOn_univ,
    show a ∘ P.point = Q.point ∘ f from funext h,← Q.embedding.continuous_iff]

theorem full_diff_iff (h : ∀ x, a (P.point x) = Q.point (f x)) :
    A.Diffeomorphism B f univ univ ↔ IsDiff a P.body.pts Q.body.pts := by
  rw [← P.full,← Q.full]
  exact P.diff_iff Q (fun x _ => h x)

theorem express_topIso (e : E ≃ₜ F) : TopIso (P.express Q e) P.body.pts Q.body.pts := by
  refine ⟨?_,(P.continuous_iff Q (P.express_apply Q e)).mp e.continuous,
    Q.express P e.symm,?_,(Q.continuous_iff P (Q.express_apply P e.symm)).mp e.symm.continuous,
    ?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := P.full.ge hx
    rw [express_apply]
    exact Q.mem _
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Q.full.ge hx
    rw [express_apply]
    exact P.mem _
  · intro x hx
    obtain ⟨y,_,rfl⟩ := P.full.ge hx
    rw [express_apply,express_apply,Homeomorph.symm_apply_apply]
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Q.full.ge hx
    rw [express_apply,express_apply,Homeomorph.apply_symm_apply]

theorem recover_homeo (ha : TopIso a P.body.pts Q.body.pts) :
    ∃ e : E ≃ₜ F, ∀ x, a (P.point x) = Q.point (e x) := by
  obtain ⟨b,hb,hl,hr⟩ := ha.inverse_exists
  obtain ⟨f,hf⟩ := P.recover_map Q ha.maps
  obtain ⟨g,hg⟩ := Q.recover_map P hb.maps
  refine ⟨⟨⟨f,g,?_,?_⟩,(P.continuous_iff Q hf).mpr ha.continuous,
    (Q.continuous_iff P hg).mpr hb.continuous⟩,hf⟩
  · intro x
    apply P.inj
    rw [← hg,← hf,hl (P.mem _)]
  · intro y
    apply Q.inj
    rw [← hf,← hg,hr (Q.mem _)]

theorem pairHomeo_iff (L : ι → Set E) (K : κ → Set F) :
    Atlas.PairHomeo L K ↔ ∃ a, TopIso a P.body.pts Q.body.pts ∧
      a '' (⋃ i, P.marks L i) = ⋃ j, Q.marks K j := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨_,P.express_topIso Q e,(P.mark_union_iff Q (P.express_apply Q e) L K).mp he⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨e,h⟩ := P.recover_homeo Q ha
    exact ⟨e,(P.mark_union_iff Q h L K).mpr he⟩

theorem pairDiffTo_iff (L : ι → Set E) (K : κ → Set F) :
    A.PairDiffTo B L K ↔ ∃ a, IsDiff a P.body.pts Q.body.pts ∧
      a '' (⋃ i, P.marks L i) = ⋃ j, Q.marks K j := by
  constructor
  · rintro ⟨f,hf,he⟩
    have h := P.express_apply Q f
    exact ⟨_,(P.full_diff_iff Q h).mp hf,(P.mark_union_iff Q h L K).mp he⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨f,h⟩ := P.recover_map Q ha.maps
    exact ⟨f,(P.full_diff_iff Q h).mpr ha,(P.mark_union_iff Q h L K).mpr he⟩

theorem pairDiff_iff (L : ι → Set E) (K : κ → Set E) :
    A.PairDiff L K ↔ Brunnian.PairDiff P.body.pts (P.marks L) (P.marks K) :=
  P.pairDiffTo_iff P L K

theorem isotopic_iff (s : Bool) (R : Set E) (L K : ι → Set E) :
    A.Isotopic s R L K ↔
      Brunnian.Isotopic s P.body.pts (P.point '' R) (P.marks L) (P.marks K) := by
  constructor
  · rintro ⟨H,hH⟩
    exact ⟨P.realizeMotion H,fun i => (P.mark_iff P (P.realize_last H) _ _).mp (hH i)⟩
  · rintro ⟨J,hJ⟩
    exact ⟨P.recoverMotion J,fun i => (P.mark_iff P (P.recover_last J) _ _).mpr (hJ i)⟩

theorem isotopic_empty_iff (s : Bool) (L K : ι → Set E) :
    A.Isotopic s ∅ L K ↔ Brunnian.Isotopic s P.body.pts ∅ (P.marks L) (P.marks K) := by
  rw [P.isotopic_iff,image_empty]

theorem isotopic_boundary_iff (s : Bool) (L K : ι → Set E) :
    A.Isotopic s A.boundary L K ↔
      Brunnian.Isotopic s P.body.pts (edge n P.body.pts) (P.marks L) (P.marks K) := by
  rw [P.isotopic_iff,P.boundary]

variable (P' : Realization A) (Q' : Realization B)

theorem change_isotopic_iff (s : Bool) (R : Set E) (L K : ι → Set E) :
    Brunnian.Isotopic s P.body.pts (P.point '' R) (P.marks L) (P.marks K) ↔
      Brunnian.Isotopic s P'.body.pts (P'.point '' R) (P'.marks L) (P'.marks K) :=
  (P.isotopic_iff s R L K).symm.trans (P'.isotopic_iff s R L K)

theorem change_pairDiff_iff (L : ι → Set E) (K : κ → Set E) :
    Brunnian.PairDiff P.body.pts (P.marks L) (P.marks K) ↔
      Brunnian.PairDiff P'.body.pts (P'.marks L) (P'.marks K) :=
  (P.pairDiff_iff L K).symm.trans (P'.pairDiff_iff L K)

theorem change_pairHomeo_iff (L : ι → Set E) (K : κ → Set F) :
    (∃ a, TopIso a P.body.pts Q.body.pts ∧ a '' (⋃ i, P.marks L i) = ⋃ j, Q.marks K j) ↔
    (∃ b, TopIso b P'.body.pts Q'.body.pts ∧ b '' (⋃ i, P'.marks L i) = ⋃ j, Q'.marks K j) :=
  (P.pairHomeo_iff Q L K).symm.trans (P'.pairHomeo_iff Q' L K)

end Brunnian.Classifying.Realization
