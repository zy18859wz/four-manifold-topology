module

public import Brunnian.Background.VanKampen

/-! # Simply connected neighborhoods of compact subsets -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology

theorem Body.simple_of_group {n : ℕ} {A : Body n} (h : Subsingleton A.π) :
    IsSimplyConnected A.pts := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun x p => ?_⟩
  have e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x A.base
  have z : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1 :=
    e.injective (h.elim _ _)
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath z)

/-- A test requiring neither nesting nor openness of the smaller sets. -/
theorem simply_connected_of_compact {T : Type} [TopologicalSpace T] {X : Set T}
    (h : ∀ K ⊆ X, IsCompact K → ∃ U, K ⊆ U ∧ U ⊆ X ∧ IsSimplyConnected U) :
    IsSimplyConnected X := by
  apply isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr
  constructor
  · obtain ⟨U,_,s,r⟩ := h ∅ (empty_subset _) isCompact_empty
    obtain ⟨x,hx⟩ := r.nonempty
    refine ⟨x,s hx,fun y hy => ?_⟩
    obtain ⟨V,w,b,c⟩ := h {x,y} (insert_subset (s hx) (singleton_subset_iff.mpr hy))
      (isCompact_singleton.insert _)
    exact (c.isPathConnected.joinedIn x (w (by simp : x ∈ ({x,y} : Set T)))
      y (w (by simp : y ∈ ({x,y} : Set T)))).mono b
  · intro x p hp
    obtain ⟨U,w,s,r⟩ := h (range p) (range_subset_iff.mpr hp) (isCompact_range p.continuous)
    obtain ⟨F,hF⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp r).2
      x p (fun t => w (mem_range_self t))
    exact ⟨F,fun z => s (hF z)⟩

/-- Enclose a connected subset of an open part in just one connected
open component of that part. -/
theorem Body.open_component {n : ℕ} (X : Body n) {B K : Region} (c : IsConnected B)
    (h : B ⊆ X.pts \ K) (k : IsClosed K) :
    ∃ U : Region, IsOpen U ∧ IsConnected (X.pts ∩ U) ∧ B ⊆ X.pts ∩ U ∧
      X.pts ∩ U ⊆ X.pts \ K := by
  let _ := X.locallyPathConnected
  let W := (Subtype.val ⁻¹' Kᶜ : Set X.pts)
  have o : IsOpen W := k.isOpen_compl.preimage continuous_subtype_val
  let C := (Subtype.val ⁻¹' B : Set X.pts)
  have e : Subtype.val '' C = B := by
    rw [image_preimage_eq_of_subset]
    rintro y hy
    exact ⟨⟨y,(h hy).1⟩,rfl⟩
  have p : IsConnected C := ⟨image_nonempty.mp (e.symm ▸ c.nonempty),
    IsInducing.subtypeVal.isPreconnected_image.mp (by rw [e]; exact c.2)⟩
  obtain ⟨z,hz⟩ := p.nonempty
  have s : C ⊆ W := fun _ hy => (h hy).2
  obtain ⟨U,ho,a⟩ := isOpen_induced_iff.mp (o.connectedComponentIn (x := z))
  have eq : X.pts ∩ U = Subtype.val '' connectedComponentIn W z := by
    rw [← a,image_preimage_eq_inter_range,Subtype.range_coe,inter_comm]
  refine ⟨U,ho,?_⟩
  rw [eq]
  exact ⟨(isConnected_connectedComponentIn_iff.mpr (s hz)).image _ continuous_subtype_val.continuousOn,
    e.ge.trans (image_mono (p.2.subset_connectedComponentIn hz s)),by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y.property,connectedComponentIn_subset W z hy⟩⟩

end Brunnian
