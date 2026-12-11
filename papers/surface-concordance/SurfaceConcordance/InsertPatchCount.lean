import SurfaceConcordance.InsertMixed
import SurfaceConcordance.SingleLiftControl
/-! The lifted double-circle sum of a regularized pinch is exactly its
inner-sphere count. The mixed pairs are excluded by connectedness alone. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open CircleCount SpatialCount Set Filter Topology
variable {T D X E : Type*} [TopologicalSpace D] [T2Space D] [TopologicalSpace T]
    [T2Space T] [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X))

include hp in
theorem control_pairs [CompactSpace D] [T2Space X] (L : C(D,E × I))
    (W : Set (D × D)) (op : IsOpen W)
    (safe : Different (spacetime p L) (spaceLift L) ⊆ W) :
    ∀ᶠ B in 𝓝 L, Different (spacetime p B) (spaceLift B) ⊆ W ∧
      ∀ z, p (B z).1 = p (L z).1 → (B z).1 = (L z).1 := by
  let V := C(D,E × I) × (D × D)
  let f (z : V) := z.1 z.2.1
  let g (z : V) := z.1 z.2.2
  have hf : Continuous f := continuous_eval.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg : Continuous g := continuous_eval.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  let bad := distinctLiftCoincidences p (Prod.fst ∘ f) (Prod.fst ∘ g) ∩
    {z : V | (f z).2 = (g z).2} ∩ (Prod.snd ⁻¹' Wᶜ)
  have hb : IsClosed bad := ((isClosed_distinctLiftCoincidences hp hf.fst hg.fst).inter
    (isClosed_eq hf.snd hg.snd)).inter (op.isClosed_compl.preimage continuous_snd)
  have hL : L ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨B,u,w⟩,⟨⟨⟨eq,ne⟩,clock⟩,hh⟩,rfl⟩
    exact hh (safe (show (u,w) ∈ _ from ⟨Prod.ext eq clock,ne⟩))
  let bad' := distinctLiftCoincidences p
    (fun z : C(D,E × I) × D => (z.1 z.2).1) (fun z => (L z.2).1)
  have hb' : IsClosed bad' := isClosed_distinctLiftCoincidences hp continuous_eval.fst
    (L.continuous.comp continuous_snd).fst
  have hL' : L ∈ (Prod.fst '' bad')ᶜ := by
    rintro ⟨⟨B,u⟩,⟨_,ne⟩,rfl⟩
    exact ne rfl
  filter_upwards [(isClosedMap_fst_of_compactSpace bad hb).isOpen_compl.mem_nhds hL,
    (isClosedMap_fst_of_compactSpace bad' hb').isOpen_compl.mem_nhds hL'] with B h h'
  refine ⟨?_,fun z e => by_contra fun ne => h' ⟨(B,z),⟨e,ne⟩,rfl⟩⟩
  rintro ⟨u,w⟩ ⟨eq,ne⟩
  exact by_contra fun no => h ⟨(B,u,w),⟨⟨⟨congrArg Prod.fst eq,ne⟩,
    congrArg (fun z : X × I => z.2) eq⟩,no⟩,rfl⟩

variable [PathConnectedSpace E] (v : E)
    (A : C(T,X × I)) (B : C(D,X × I)) (L : C(T,E)) (R : C(D,E))
    (ha : ∀ z, p (L z) = (A z).1) (hb : ∀ z, p (R z) = (B z).1)
    {j : OpenPartialHomeomorph D T} {K : Set D}
    (patch : Patch A B j K) (eq : ∀ u ∈ K, R u = L (j u))

include eq patch in
theorem patch_label (z : OrderedDouble A) :
    mapLabel p v B R hb (patch.pair z) = mapLabel p v A L ha z := by
  have e (w : OrderedDouble A) : R (j.symm w.val.1) = L w.val.1 :=
    (eq _ (interior_subset (patch.contains w).2)).trans (congrArg L (j.right_inv (patch.contains w).1))
  change fiberPairLabel p v (R (j.symm z.val.1)) (R (j.symm z.val.2)) _ = _
  have e' : R (j.symm z.val.2) = L z.val.2 := e z.swap
  simp only [mapLabel,e z,e']

include hp patch eq in
theorem patch_count [Finite (Crossed A (pointedSubgroup p v) (mapLabel p v A L ha))]
    [Finite (Crossed B (pointedSubgroup p v) (mapLabel p v B R hb))]
    (only : Different B R ⊆ pieces j.source K) :
    genericVector (mapLabel p v B R hb) = genericVector (mapLabel p v A L ha) := by
  classical
  let H := pointedSubgroup p v
  let a := mapLabel p v A L ha
  let b := mapLabel p v B R hb
  let i := patch.inclusion
  have h (z : OrderedDouble A) : b (i.pair z) = a z := patch_label p v A B L R ha hb patch eq z
  have sur : Function.Surjective (i.crossed a b h) := by
    intro k
    obtain ⟨z,hz⟩ := k.property.2.1.nonempty
    apply (i.in_image_iff a b h k hz).mpr
    have cond (u : OrderedDouble B) (hu : u ∈ orderedOver k.val.1) : u.val ∈ pieces j.source K := by
      apply only
      refine ⟨u.property.2,fun e => k.val.2.property.2 ((k.property.2.2 u hu).symm.trans ?_)⟩
      exact (fiberPairLabel_identity_iff p v hp (spatialEq p B R hb u)).mpr e
    have hk := not_mixed j.open_source patch.inside _ k.property.2.1 cond hz
    exact patch.pair_range z ⟨interior_subset hk.1,interior_subset hk.2⟩
  let t := Equiv.ofBijective (i.crossed a b h) ⟨i.crossed_inj a b h,sur⟩
  let _ := Fintype.ofFinite (Crossed A H a)
  let _ := Fintype.ofFinite (Crossed B H b)
  unfold genericVector
  rw [← Equiv.sum_comp t]
  rfl
end SurfaceConcordance.Sphere
