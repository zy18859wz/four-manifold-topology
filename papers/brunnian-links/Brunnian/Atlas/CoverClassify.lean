module

public import Brunnian.Atlas.CoverBasic
public import Brunnian.Geometry.Pieces

/-!
# Smooth covers with prescribed image in the fundamental group

Open parts of a model have small simply connected neighborhoods.
The resulting charts on the base suffice for the discrete coset
construction. Its total space carries the pullback smooth structure.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function Topology

variable {n : ℕ} {F : Type} [TopologicalSpace F]

/-- Shrink the target of a chart before applying the model's local
simple connectivity, so that the whole patch stays in the target. -/
theorem small_model (M : Body n) {x : M.pts} {O : Set M.pts} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ U, x ∈ U ∧ U ⊆ O ∧ IsOpen U ∧ IsSimplyConnected U := by
  let _ := M.locallyPathConnected
  obtain ⟨S,⟨hS,hxS,cS⟩,sub⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp (hO.mem_nhds hx)
  obtain ⟨W,hW,eW⟩ := relative_open hS
  have hm : ManifoldDim n (Subtype.val '' S) := by
    rw [eW]
    refine ⟨M.manifold.1,M.manifold.2.1,fun z hz => ?_⟩
    exact (M.manifold.2.2 _ hz.1).localize hW hz.2 (by rw [inter_assoc,inter_self])
  let D : Body n := {
    pts := Subtype.val '' S
    base := ⟨x.val,mem_image_of_mem _ hxS⟩
    pc := isPathConnected_iff_pathConnectedSpace.mp (cS.image continuous_subtype_val)
    manifold := hm }
  obtain ⟨N⟩ := Classifying.neighborhoods D
  let e : S ≃ₜ D.pts := IsEmbedding.subtypeVal.homeomorphImage S
  let z : S := ⟨x,hxS⟩
  let U := e ⁻¹' N.patch (e z)
  refine ⟨Subtype.val '' U,⟨z,N.center _,rfl⟩,?_,
    hS.isOpenEmbedding_subtypeVal.isOpenMap U ((N.isOpen _).preimage e.continuous),?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact sub y.property
  · exact IsEmbedding.subtypeVal.isSimplyConnected_image.mpr
      (e.isSimplyConnected_preimage.mpr (N.simple _))

theorem neighborhoods (B : Atlas n F) : Nonempty (Neighborhoods F) := by
  have h (x : F) : ∃ U : Set F, x ∈ U ∧ IsOpen U ∧ IsSimplyConnected U := by
    let e := B.chart x
    obtain ⟨U,hx,sub,hU,cU⟩ := small_model (B.model x) e.open_target (e.mapsTo (B.center x))
    have he := e.symm.homeomorphOfImageSubsetSource sub rfl
    let _ := cU.simplyConnectedSpace
    exact ⟨e.symm '' U,⟨_,hx,e.left_inv (B.center x)⟩,
      e.symm.isOpen_image_of_subset_source hU sub,
      he.symm.toHomotopyEquiv.simplyConnectedSpace⟩
  choose U hx ho hc using h
  exact ⟨⟨U,hx,ho,hc⟩⟩

variable [ConnectedSpace F] (B : Atlas n F) (y : F) (H : Subgroup (FundamentalGroup F y))

/-- Every subgroup occurs at a specified point of a connected smooth
cover. The fiber bijections also apply when the index is infinite. -/
theorem classify :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (A : Atlas n E) (p : A.Covering B) (x : E) (hx : p.f x = y),
      (p.πAt hx).range = H ∧ ∀ z : F, Nonempty ((FundamentalGroup F y ⧸ H) ≃ p.Fiber z) := by
  let _ := B.path
  let _ := B.locally_path
  obtain ⟨N⟩ := B.neighborhoods
  obtain ⟨E,t,c,f,x,hx,hf,hr,he⟩ := classifying_space N y H
  obtain ⟨A,ha⟩ := B.pullback hf.isLocalHomeomorph
  have ho : Surjective f := by
    intro z
    let u := (he z).some (QuotientGroup.mk (1 : FundamentalGroup F y))
    exact ⟨_,u.property⟩
  exact ⟨E,t,c,A,⟨f,ho,hf,ha⟩,x,hx,hr,he⟩

theorem classify_finite (hH : H.FiniteIndex) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (A : Atlas n E) (p : A.Covering B) (x : E) (hx : p.f x = y),
      (p.πAt hx).range = H ∧ p.Degree H.index := by
  obtain ⟨E,t,c,A,p,x,hx,hr,_⟩ := B.classify y H
  exact ⟨E,t,c,A,p,x,hx,hr,(p.degree_iff_at hx).mpr
    ⟨Nat.pos_of_ne_zero hH.index_ne_zero,congrArg Subgroup.index hr⟩⟩

end Brunnian.Classifying.Atlas
