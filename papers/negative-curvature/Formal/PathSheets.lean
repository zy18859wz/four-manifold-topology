module

public import Formal.PathModel

@[expose] public section
noncomputable section
namespace Niu

namespace Paths
open Set Topology

variable {M : Type} [TopologicalSpace M] {q : M} {a b c : Point q} {U : Set M}

theorem self_sheet (ha : a.pt ∈ U) : a ∈ sheet a U := by
  refine ⟨Path.refl a.pt, ?_, Path.Homotopic.Quotient.trans_refl _⟩
  rwa [Path.refl_range, singleton_subset_iff]

theorem sheet_target (h : b ∈ sheet a U) : b.pt ∈ U := by
  obtain ⟨p,hp,_⟩ := h
  exact hp p.target_mem_range

theorem sheet_symm (h : b ∈ sheet a U) : a ∈ sheet b U := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p.symm,by rwa [Path.symm_range],?_⟩
  change a.cls.trans (Path.Homotopic.Quotient.mk p) = b.cls at he
  change b.cls.trans (Path.Homotopic.Quotient.mk p.symm) = a.cls
  rw [Path.Homotopic.Quotient.mk_symm,← he, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

theorem sheet_trans (h : b ∈ sheet a U) (k : c ∈ sheet b U) : c ∈ sheet a U := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨r,hr,hr'⟩ := k
  refine ⟨p.trans r,by rw [Path.trans_range]; exact union_subset hp hr,?_⟩
  change a.cls.trans (Path.Homotopic.Quotient.mk (p.trans r)) = c.cls
  rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc]
  exact (congrArg (fun u : Path.Homotopic.Quotient q b.pt => u.trans ⟦r⟧) he).trans hr'

theorem sheet_eq (h : b ∈ sheet a U) : sheet b U = sheet a U :=
  Subset.antisymm (fun _ => sheet_trans h) (fun _ => sheet_trans (sheet_symm h))

theorem sheet_open (a : Point q) {U : Set M} (h : IsOpen U) : IsOpen (sheet a U) := by
  apply (open_iff _).mpr
  exact fun b hb => ⟨U,h,sheet_target hb,(sheet_eq hb).subset⟩

theorem sheet_unique (h : Small U) (hb : b ∈ sheet a U) (hc : c ∈ sheet a U)
    (he : b.pt = c.pt) : b = c := by
  rcases b with ⟨y,u⟩
  rcases c with ⟨z,v⟩
  change y = z at he
  subst z
  obtain ⟨p,hp,hp'⟩ := hb
  obtain ⟨r,hr,hr'⟩ := hc
  have e : u = v := hp'.symm.trans ((congrArg a.cls.trans
    (Path.Homotopic.Quotient.eq.mpr (h.2.2 p r hp hr))).trans hr')
  rw [e]

theorem sheet_exists (h : IsPathConnected U) (ha : a.pt ∈ U) {y : M} (hy : y ∈ U) :
    ∃ b ∈ sheet a U, b.pt = y := by
  obtain ⟨p,hp⟩ := h.joinedIn _ ha _ hy
  refine ⟨⟨y,a.cls.trans ⟦p⟧⟩,⟨p,?_,rfl⟩,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact hp t

@[fun_prop] theorem continuous_pt (q : M) : Continuous (Point.pt (q := q)) := by
  apply continuous_def.mpr
  intro U hU
  apply (open_iff _).mpr
  exact fun a ha => ⟨U,hU,ha,fun _ hb => sheet_target hb⟩

theorem isOpenMap_pt (h : Basis M) (q : M) : IsOpenMap (Point.pt (q := q)) := by
  intro S hs
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨V,hV,hv,hb⟩ := (open_iff S).mp hs a ha
  obtain ⟨U,hU,hu,hUV⟩ := h _ _ hV hv
  refine ⟨U,?_,hU.1,hu⟩
  intro y hy
  obtain ⟨b,hb',he⟩ := sheet_exists hU.2.1 hu hy
  exact ⟨b,hb (sheet_mono a hUV hb'),he⟩

/-- A single sheet over a small open set is sent homeomorphically onto it. -/
def sheetHomeo (h : Basis M) (hU : Small U) (ha : a.pt ∈ U) : ↥(sheet a U) ≃ₜ ↥U := by
  let f : ↥(sheet a U) → M := Point.pt ∘ Subtype.val
  have hf (z : ↥(sheet a U)) : f z ∈ U := sheet_target z.property
  have hb : Function.Bijective (codRestrict f U hf) := by
    constructor
    · intro z w he
      exact Subtype.ext (sheet_unique hU z.property w.property (congrArg Subtype.val he))
    · intro y
      obtain ⟨b,hb,e⟩ := sheet_exists hU.2.1 ha y.property
      exact ⟨⟨b,hb⟩,Subtype.ext e⟩
  exact (Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen
    (((continuous_pt q).comp continuous_subtype_val).subtype_mk _)
    (((isOpenMap_pt h q).comp (sheet_open a hU.1).isOpenMap_subtype_val).codRestrict _)

theorem sheetHomeo_pt (h : Basis M) (hU : Small U) (ha : a.pt ∈ U) (y : U) :
    ((sheetHomeo h hU ha).symm y).val.pt = y.val :=
  congrArg Subtype.val ((sheetHomeo h hU ha).apply_symm_apply y)

private theorem open_slices {Y I Z : Type} [TopologicalSpace Y] [TopologicalSpace I]
    [TopologicalSpace Z] {φ : Y × I → Z}
    (h : ∀ i, IsOpenMap (fun y => φ (y,i))) : IsOpenMap φ := by
  intro A hA
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨u,i⟩,hu,rfl⟩
  refine ⟨_,?_,h i _ (hA.preimage (continuous_id.prodMk (continuous_const (y := i)))),
    ⟨u,hu,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨(y,i),hy,rfl⟩

/-- The sheets are indexed by the actual discrete fiber. Surjectivity
of the full projection is independent of this local calculation. -/
theorem covering (h : Basis M) (q : M) : IsCoveringMap (Point.pt (q := q)) := by
  intro x
  obtain ⟨U,hU,hx,_⟩ := h x univ isOpen_univ (mem_univ _)
  let I := ↥((Point.pt (q := q)) ⁻¹' {x})
  have hi (i : I) : i.val.pt = x := i.property
  have hu (i : I) : i.val.pt ∈ U := (hi i).symm ▸ hx
  have hd : DiscreteTopology I := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro i
    have e : ({i} : Set I) = Subtype.val ⁻¹' (sheet i.val U) := by
      ext j
      constructor
      · rintro (rfl : j = i)
        exact self_sheet (hu _)
      · intro hj
        exact Subtype.ext (sheet_unique hU hj (self_sheet (hu i)) ((hi j).trans (hi i).symm))
    rw [e]
    exact (sheet_open _ hU.1).preimage continuous_subtype_val
  let φ : U × I → Point q := fun z => ((sheetHomeo h hU (hu z.2)).symm z.1).val
  have hφ (u : U) (i : I) : (φ (u,i)).pt = u.val := sheetHomeo_pt h hU (hu i) u
  have hmem (u : U) (i : I) : φ (u,i) ∈ sheet i.val U :=
    ((sheetHomeo h hU (hu i)).symm u).property
  let t := codRestrict φ ((Point.pt (q := q)) ⁻¹' U) (fun z => sheet_target (hmem z.1 z.2))
  have ht : Function.Bijective t := by
    constructor
    · rintro ⟨u,i⟩ ⟨v,j⟩ he
      have he' : φ (u,i) = φ (v,j) := congrArg Subtype.val he
      have huv : u = v := Subtype.ext ((hφ u i).symm.trans
        ((congrArg Point.pt he').trans (hφ v j)))
      have hji : φ (u,i) ∈ sheet j.val U := he'.symm ▸ hmem v j
      have hij : i = j := Subtype.ext (sheet_unique hU (sheet_symm (hmem u i))
        (sheet_symm hji) ((hi i).trans (hi j).symm))
      exact Prod.ext huv hij
    · intro z
      obtain ⟨b,hb,e⟩ := sheet_exists hU.2.1 (show z.val.pt ∈ U from z.property) hx
      let i : I := ⟨b,e⟩
      let u : U := ⟨z.val.pt,z.property⟩
      exact ⟨(u,i),Subtype.ext (sheet_unique hU (hmem u i) (sheet_symm hb) (hφ u i))⟩
  have hc : Continuous t := by
    apply Continuous.subtype_mk
    apply continuous_prod_of_discrete_right.mpr
    intro i
    exact continuous_subtype_val.comp (sheetHomeo h hU (hu i)).symm.continuous
  have ho : IsOpenMap t := by
    apply IsOpenMap.codRestrict
    apply open_slices
    intro i
    exact (sheet_open _ hU.1).isOpenMap_subtype_val.comp (sheetHomeo h hU (hu i)).symm.isOpenMap
  let H := (Equiv.ofBijective t ht).toHomeomorphOfContinuousOpen hc ho
  refine ⟨hd,U,hx,hU.1,hU.1.preimage (continuous_pt q),H.symm,?_⟩
  intro z
  obtain ⟨⟨u,i⟩,rfl⟩ := H.surjective z
  rw [H.symm_apply_apply]
  exact (hφ u i).symm

/-- The open sheets above small neighborhoods form a path-connected basis. -/
theorem locallyPathConnected (h : Basis M) (q : M) : LocallyPathConnectedSpace (Point q) := by
  refine ⟨fun z => ⟨fun {S} => ?_⟩⟩
  constructor
  · intro hs
    obtain ⟨T,hT,hTo,hz⟩ := mem_nhds_iff.mp hs
    obtain ⟨V,hV,hv,ht⟩ := (open_iff T).mp hTo z hz
    obtain ⟨U,hU,hu,hUV⟩ := h z.pt V hV hv
    have hp : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hU.2.1
    have hpc : IsPathConnected (sheet z U) :=
      isPathConnected_iff_pathConnectedSpace.mpr (sheetHomeo h hU hu).symm.pathConnectedSpace
    exact ⟨sheet z U,⟨(sheet_open z hU.1).mem_nhds (self_sheet hu),hpc⟩,
      (sheet_mono z hUV).trans (ht.trans hT)⟩
  · rintro ⟨W,⟨hW,_⟩,hw⟩
    exact Filter.mem_of_superset hW hw

end Paths

end Niu
