import SurfaceConcordance.ImageCircles
import SurfaceConcordance.BandCutoff

/-! Enumerate all sheet-exchanging circles of a track directly from a finite
family of disjoint swap-equivariant parametrizations of its ordered locus.
No assumption on the labels, clock, orientation or genericity enters here. -/
noncomputable section
namespace SurfaceConcordance.Toggle
open Set Topology CircleCount Band Geometric
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev model := criticalSlice cutoff 1 1
private def angle : UnitAddCircle ≃ₜ OrderedDouble model :=
  orderedParam cutoff_even cutoff_at_zero (by norm_num) (by norm_num)
private def orbit : UnorderedDouble model ≃ₜ UnitAddCircle :=
  unorderedCircle cutoff_even cutoff_at_zero (by norm_num) (by norm_num)

private def component : AllCrossed model := by
  letI := angle.pathConnectedSpace
  letI := orbit.symm.pathConnectedSpace
  let k : ConnectedComponents (UnorderedDouble model) := ConnectedComponents.mk (orbit.symm 0)
  have hk : componentSet k = univ := Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  have ho : orderedOver k = univ := by simp [orderedOver,hk]
  exact ⟨k,⟨(Homeomorph.setCongr hk).trans ((Homeomorph.Set.univ _).trans orbit)⟩,
    ho ▸ isConnected_univ⟩

private theorem over_model : orderedOver component.val = univ := by
  letI := orbit.symm.pathConnectedSpace
  have hk : componentSet component.val = univ :=
    Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  simp [orderedOver,hk]

variable {M Q ι : Type*} [TopologicalSpace M] [T2Space M] {A : M → Q}
    [Finite ι] (e : ι → UnitAddCircle → OrderedDouble A) (ce : ∀ i,Continuous (e i))
    (inj : ∀ i, Function.Injective (e i))
    (sw : ∀ i θ, e i (θ + Band.half) = (e i θ).swap)
    (sep : ∀ i j x y, e i x = e j y → i = j)
    (cover : ∀ z, ∃ i x, e i x = z)

include ce sep cover in
private theorem clopen (i : ι) : IsClopen (range (e i)) := by
  letI : T2Space (OrderedDouble A) := inferInstanceAs (T2Space {z : M × M // _})
  have cl (k) := (isCompact_range (ce k)).isClosed
  have eq : (range (e i))ᶜ = ⋃ j : {k // k ≠ i}, range (e j.val) := by
    ext z
    constructor
    · intro h
      obtain ⟨j,x,rfl⟩ := cover z
      exact mem_iUnion.mpr ⟨⟨j,fun hji => h (hji ▸ mem_range_self x)⟩,mem_range_self x⟩
    · intro h
      obtain ⟨j,x,rfl⟩ := mem_iUnion.mp h
      rintro ⟨y,hy⟩
      exact j.property (sep _ _ x y hy.symm)
  refine ⟨cl i,isClosed_compl_iff.mp ?_⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun j => cl j.val

private def inclusion (i : ι) : Sphere.Inclusion model A where
  pair := e i ∘ angle.symm
  embedding := by
    letI : T2Space (OrderedDouble A) := inferInstanceAs (T2Space {z : M × M // _})
    exact ((ce i).isClosedEmbedding (inj i)).isEmbedding.comp angle.symm.isEmbedding
  clopen := by
    rw [Set.range_comp,angle.symm.surjective.range_eq,image_univ]
    exact clopen e ce sep cover i
  swap := by
    intro p
    obtain ⟨θ,rfl⟩ := angle.surjective p
    have eq : angle (θ + Band.half) = (angle θ).swap :=
      orderedParam_swap cutoff_even cutoff_at_zero (by norm_num) (by norm_num) θ
    rw [← eq]
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply,sw]

private def counted (i : ι) : AllCrossed A :=
  (inclusion e ce inj sw sep cover i).allMap component

private theorem ordered (i : ι) :
    orderedOver (counted e ce inj sw sep cover i).val = range (e i) := by
  let j := inclusion e ce inj sw sep cover i
  change orderedOver (j.component component.val) = range (e i)
  rw [← j.ordered_image,over_model,image_univ]
  change range (e i ∘ angle.symm) = _
  rw [Set.range_comp,angle.symm.surjective.range_eq,image_univ]

private theorem bijective : Function.Bijective (counted e ce inj sw sep cover) := by
  constructor
  · intro i j hij
    have h : range (e i) = range (e j) := by
      rw [← ordered e ce inj sw sep cover,← ordered e ce inj sw sep cover,hij]
    obtain ⟨y,hy⟩ := (show e i 0 ∈ range (e j) by rw [← h]; exact mem_range_self _)
    exact sep i j 0 y hy.symm
  · intro k
    obtain ⟨z,hz⟩ := k.property.2.nonempty
    obtain ⟨i,x,rfl⟩ := cover z
    have h : e i x ∈ orderedOver (counted e ce inj sw sep cover i).val := by
      rw [ordered]
      exact mem_range_self _
    exact ⟨i,Subtype.ext ((show ConnectedComponents.mk (forgetOrder (e i x)) =
      (counted e ce inj sw sep cover i).val from h).symm.trans hz)⟩

/-- A bijection onto the genuine components, including identity-labelled ones. -/
def allEquiv : ι ≃ AllCrossed A :=
  Equiv.ofBijective _ (bijective e ce inj sw sep cover)

theorem all_ordered (i : ι) :
    orderedOver (allEquiv e ce inj sw sep cover i).val = range (e i) :=
  ordered e ce inj sw sep cover i

/-- No unordered component is left out, even before imposing the crossing
condition. Hence no extra double curves occur besides those enumerated. -/
theorem components_bijective :
    Function.Bijective (fun i => (allEquiv e ce inj sw sep cover i).val) := by
  constructor
  · intro i j h
    exact (allEquiv e ce inj sw sep cover).injective (Subtype.ext h)
  · intro k
    obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨z,rfl⟩ := Quotient.mk_surjective u
    obtain ⟨i,x,rfl⟩ := cover z
    have h : e i x ∈ orderedOver (allEquiv e ce inj sw sep cover i).val := by
      rw [all_ordered]
      exact mem_range_self _
    exact ⟨i,(show ConnectedComponents.mk (forgetOrder (e i x)) =
      (allEquiv e ce inj sw sep cover i).val from h).symm⟩

include ce inj sw sep cover in
theorem all_exchange (k : ConnectedComponents (UnorderedDouble A)) :
    Nonempty (componentSet k ≃ₜ UnitAddCircle) ∧ IsConnected (orderedOver k) := by
  obtain ⟨i,rfl⟩ := (components_bijective e ce inj sw sep cover).2 k
  exact (allEquiv e ce inj sw sep cover i).property

theorem total_eq {S X : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace X]
    {f g : C(S,X)} (A : Track f g) (L : Finset ℕ+)
    (e : ↥L → UnitAddCircle → OrderedDouble A.map) (ce : ∀ i, Continuous (e i))
    (inj : ∀ i, Function.Injective (e i))
    (sw : ∀ i θ, e i (θ + Band.half) = (e i θ).swap)
    (sep : ∀ i j x y, e i x = e j y → i = j)
    (cover : ∀ z, ∃ i x, e i x = z) :
    Geometric.totalCrossings A = (L.card : ℕ∞) := by
  unfold totalCrossings
  rw [← ENat.card_congr (allEquiv e ce inj sw sep cover)]
  simp

end SurfaceConcordance.Toggle
