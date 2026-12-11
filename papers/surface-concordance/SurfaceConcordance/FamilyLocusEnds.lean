import SurfaceConcordance.FamilyLocus

/-! The synchronized coincidence locus and its endpoints. The last target
coordinate added by `total` is the deformation parameter, distinct from the
clock of each individual track. Neither clock nor space coordinate needs to
be a submersion for the endpoint homeomorphisms. -/
noncomputable section
namespace SurfaceConcordance.FamilyLocus
open Topology
variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]

def slice (A : C(I × M,Y)) (r : I) : C(M,Y) :=
  ⟨fun x => A (r,x), A.continuous.comp (continuous_const.prodMk continuous_id)⟩

def total (A : C(I × M,Y)) : C(I × M,Y × I) :=
  ⟨fun z => (A z,z.1), A.continuous.prodMk continuous_fst⟩

variable (A : C(I × M,Y))

theorem synchronized (q : OrderedDouble (total A)) : q.val.1.1 = q.val.2.1 :=
  congrArg Prod.snd q.property.2

def parameter : UnorderedDouble (total A) → I :=
  Quotient.lift (fun q => q.val.1.1) (by
    intro q q'
    rintro (rfl | rfl)
    · rfl
    · exact synchronized A q)

theorem parameter_continuous : Continuous (parameter A) :=
  quotient_forgetOrder.continuous_iff.mpr
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))

variable (r : I)

def orderedIncl (q : OrderedDouble (slice A r)) : OrderedDouble (total A) :=
  ⟨((r,q.val.1),(r,q.val.2)),fun e => q.property.1 (congrArg Prod.snd e),
    Prod.ext q.property.2 rfl⟩

theorem orderedIncl_continuous : Continuous (orderedIncl A r) :=
  ((continuous_const.prodMk (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem orderedIncl_injective : Function.Injective (orderedIncl A r) :=
  fun _ _ h => Subtype.ext (congrArg (fun q => (q.val.1.2,q.val.2.2)) h)

theorem orderedIncl_swap (q : OrderedDouble (slice A r)) :
    orderedIncl A r q.swap = (orderedIncl A r q).swap := rfl

def unorderedIncl : UnorderedDouble (slice A r) → UnorderedDouble (total A) :=
  Quotient.map (orderedIncl A r) (by
    intro q q'
    rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl)

theorem unorderedIncl_continuous : Continuous (unorderedIncl A r) :=
  quotient_forgetOrder.continuous_iff.mpr
    (quotient_forgetOrder.continuous.comp (orderedIncl_continuous A r))

theorem unorderedIncl_injective : Function.Injective (unorderedIncl A r) := by
  intro x y
  obtain ⟨q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨w,rfl⟩ := Quotient.exists_rep y
  exact fun e => (forgetOrder_eq_iff q w).mpr
    (((forgetOrder_eq_iff (orderedIncl A r q) (orderedIncl A r w)).mp e).imp
      (fun h => orderedIncl_injective A r h) (fun h => orderedIncl_injective A r h))

@[simp] theorem unorderedIncl_forget (q : OrderedDouble (slice A r)) :
    unorderedIncl A r (forgetOrder q) = forgetOrder (orderedIncl A r q) := rfl

@[simp] theorem parameter_incl (u : UnorderedDouble (slice A r)) :
    parameter A (unorderedIncl A r u) = r := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  rfl

def level : Set (UnorderedDouble (total A)) := {u | parameter A u = r}

theorem closed_level : IsClosed (level A r) :=
  isClosed_eq (parameter_continuous A) continuous_const

def orderedFiber : OrderedDouble (slice A r) ≃ₜ (forgetOrder ⁻¹' level A r) where
  toFun q := ⟨orderedIncl A r q,rfl⟩
  invFun q := by
    let a := q.val.val.1
    let b := q.val.val.2
    have ha : a.1 = r := q.property
    have hb : b.1 = r := (synchronized A q.val).symm.trans ha
    refine ⟨(a.2,b.2),fun h => q.val.property.1 (Prod.ext (synchronized A q.val) h),?_⟩
    change A (r,a.2) = A (r,b.2)
    rw [show (r,a.2) = a from Prod.ext ha.symm rfl,
      show (r,b.2) = b from Prod.ext hb.symm rfl]
    exact congrArg Prod.fst q.val.property.2
  left_inv _ := rfl
  right_inv q := by
    have ha : q.val.val.1.1 = r := q.property
    have hb : q.val.val.2.1 = r := (synchronized A q.val).symm.trans ha
    exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext ha.symm rfl) (Prod.ext hb.symm rfl)))
  continuous_toFun := (orderedIncl_continuous A r).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun q : (forgetOrder ⁻¹' level A r) => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_snd.comp (continuous_fst.comp h)).prodMk
      (continuous_snd.comp (continuous_snd.comp h))).subtype_mk _

theorem unorderedIncl_range : Set.range (unorderedIncl A r) = level A r := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact parameter_incl A r v
  · intro hu
    obtain ⟨q,rfl⟩ := Quotient.exists_rep u
    obtain ⟨w,e⟩ := (orderedFiber A r).surjective ⟨q,hu⟩
    exact ⟨forgetOrder w,congrArg (fun t : (forgetOrder ⁻¹' level A r) => forgetOrder t.val) e⟩

/-- The endpoint quotient carries exactly its intrinsic quotient topology.
The inverse descends by the restricted ordering cover, even if the full
family coincidence space is noncompact. -/
def unorderedFiber [T2Space M] : UnorderedDouble (slice A r) ≃ₜ level A r := by
  let i : UnorderedDouble (slice A r) → level A r :=
    fun u => ⟨unorderedIncl A r u,parameter_incl A r u⟩
  let b := (level A r).restrictPreimage (forgetOrder (A := total A))
  have hb : IsQuotientMap b := (OrderedDouble.isCoveringMap_forgetOrder.restrictPreimage _).isQuotientMap
    (Set.restrictPreimage_surjective _ Quotient.mk_surjective)
  let e : UnorderedDouble (slice A r) ≃ level A r :=
    Equiv.ofBijective i ⟨fun _ _ h => unorderedIncl_injective A r (congrArg Subtype.val h),
      fun u => by
        obtain ⟨v,hv⟩ := (show u.val ∈ Set.range (unorderedIncl A r) by
          rw [unorderedIncl_range]; exact u.property)
        exact ⟨v,Subtype.ext hv⟩⟩
  refine ⟨e,(unorderedIncl_continuous A r).subtype_mk _,hb.continuous_iff.mpr ?_⟩
  have eq : e.symm ∘ b = forgetOrder ∘ (orderedFiber A r).symm := by
    funext z
    obtain ⟨w,rfl⟩ := (orderedFiber A r).surjective z
    rw [Function.comp_apply,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact e.symm_apply_apply (forgetOrder w)
  change Continuous (e.symm ∘ b)
  rw [eq]
  exact quotient_forgetOrder.continuous.comp (orderedFiber A r).symm.continuous

theorem orderedIncl_embedding : IsEmbedding (orderedIncl A r) :=
  IsEmbedding.subtypeVal.comp (orderedFiber A r).isEmbedding

theorem unorderedIncl_embedding [T2Space M] : IsEmbedding (unorderedIncl A r) :=
  IsEmbedding.subtypeVal.comp (unorderedFiber A r).isEmbedding

theorem orderedIncl_over_image (S : Set (UnorderedDouble (slice A r))) :
    orderedIncl A r '' (forgetOrder ⁻¹' S) = forgetOrder ⁻¹' (unorderedIncl A r '' S) := by
  ext q
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨forgetOrder w,hw,rfl⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨w,rfl⟩ := Quotient.exists_rep u
    rcases (forgetOrder_eq_iff (orderedIncl A r w) q).mp he with rfl|rfl
    · exact ⟨w,hu,rfl⟩
    · have eq : forgetOrder w.swap = forgetOrder w := (forgetOrder_eq_iff _ _).mpr (Or.inr rfl)
      exact ⟨w.swap,by change forgetOrder w.swap ∈ S; rw [eq]; exact hu,rfl⟩

def orderedOverImage (S : Set (UnorderedDouble (slice A r))) :
    (forgetOrder ⁻¹' S) ≃ₜ (forgetOrder ⁻¹' (unorderedIncl A r '' S)) :=
  ((orderedIncl_embedding A r).homeomorphImage _).trans (Homeomorph.setCongr (orderedIncl_over_image A r S))

end SurfaceConcordance.FamilyLocus
