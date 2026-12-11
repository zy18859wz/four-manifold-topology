import SurfaceConcordance.InsertDiskCompress

/-! Extension by the unchanged map on the exterior of an embedded cell. -/
noncomputable section
namespace SurfaceConcordance.Sphere.Disk
open Set Topology
open scoped Classical
set_option maxHeartbeats 650000
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CompactSpace X]

theorem localize (D B : C(X,Y)) (e : C(Box,X)) (inj : Function.Injective e)
    (op : IsOpen (e '' (Cube.boundary (Fin 3))ᶜ))
    (out : ∀ z ∉ (e '' (Cube.boundary (Fin 3))ᶜ), B z = D z)
    (V : Set X) (ov : IsOpen V) (hv : e mid ∈ V) :
    ∃ C : C(X,Y), B.HomotopicRel C (e '' (Cube.boundary (Fin 3))ᶜ)ᶜ ∧
      ∀ z ∉ V, C z = D z := by
  let U := e '' (Cube.boundary (Fin 3))ᶜ
  have ex (z : Box) : e z ∈ U ↔ z ∉ Cube.boundary (Fin 3) :=
    by
      constructor
      · rintro ⟨u,h,hu⟩
        exact inj hu ▸ h
      · exact fun h => ⟨z,h,rfl⟩
  obtain ⟨L,⟨H⟩,hl⟩ := compress (D.comp e) (B.comp e)
    (fun z hz => out _ (fun h => (ex z).mp h hz))
    (e ⁻¹' V) (ov.preimage e.continuous) hv
  let q := Function.invFun e
  have qe : Function.LeftInverse q e := Function.leftInverse_invFun inj
  let f (u : I × X) := if u.2 ∈ U then H (u.1,q u.2) else B u.2
  have fe (t : I) (z : Box) : f (t,e z) = H (t,z) := by
    by_cases h : e z ∈ U
    · simp only [f,ite_eq_left h,qe z]
    · have hz := not_not.mp (mt (ex z).mpr h)
      simpa only [f,ite_eq_right h,ContinuousMap.comp_apply] using (H.eq_fst t hz).symm
  let _ : CompactSpace ↥(Uᶜ) := isCompact_iff_compactSpace.mp op.isClosed_compl.isCompact
  let π : Box ⊕ ↥(Uᶜ) → X := Sum.elim e Subtype.val
  have sur : Function.Surjective π := by
    intro x
    by_cases h : x ∈ U
    · obtain ⟨z,_,rfl⟩ := h
      exact ⟨.inl z,rfl⟩
    · exact ⟨.inr ⟨x,h⟩,rfl⟩
  have cf : Continuous f := by
    let π' : (I × Box) ⊕ (I × ↥(Uᶜ)) → I × X :=
      Sum.elim (fun u => (u.1,e u.2)) (fun u => (u.1,u.2.val))
    have sur' : Function.Surjective π' := by
      rintro ⟨t,x⟩
      obtain ⟨z,rfl⟩ := sur x
      rcases z with z|z
      · exact ⟨.inl (t,z),rfl⟩
      · exact ⟨.inr (t,z),rfl⟩
    have cont' : Continuous π' := by
      unfold π'
      apply continuous_sum_dom.mpr
      constructor
      · exact continuous_fst.prodMk (e.continuous.comp continuous_snd)
      · exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    rw [(IsQuotientMap.of_surjective_continuous sur' cont').continuous_iff]
    apply continuous_sum_dom.mpr
    constructor
    · exact H.continuous.congr fun u => (fe u.1 u.2).symm
    · exact (B.continuous.comp (continuous_subtype_val.comp continuous_snd)).congr
        fun u => (show f (u.1,u.2.val) = _ from ite_eq_right u.2.property).symm
  let C : C(X,Y) := ⟨fun z => f (1,z),cf.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨C,⟨{ toFun := f
               continuous_toFun := cf
               map_zero_left := ?_
               map_one_left := fun z => rfl
               prop' := ?_ }⟩,?_⟩
  · intro z
    by_cases h : z ∈ U
    · obtain ⟨u,_,rfl⟩ := h
      exact (fe 0 u).trans (H.apply_zero u)
    · exact ite_eq_right h
  · intro t z h
    exact ite_eq_right h
  · intro z hz
    by_cases h : z ∈ U
    · obtain ⟨u,_,rfl⟩ := h
      exact (fe 1 u).trans ((H.apply_one u).trans (hl _ hz))
    · exact (show f (1,z) = B z from ite_eq_right h).trans (out z h)

end SurfaceConcordance.Sphere.Disk
