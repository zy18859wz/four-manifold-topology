import EmbeddedSurfaces.Geometry.RimNarrowSite

/-! A single basepoint outside every closed band can be chosen before any
of the surgeries. Positive rescalings preserve the parametrized core. -/
noncomputable section
open Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Rim.History
variable {S : ClosedOriented 2}

theorem Site.dense_off_core (A : Site S) : Dense (range (AnnularCut.core A.cylinder))ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hu hU
  obtain ⟨x,hx⟩:=hU
  by_cases h : x∈range (AnnularCut.core A.cylinder)
  · obtain ⟨z,rfl⟩:=h
    let f : ℝ → S.carrier := fun t => A.cylinder (z,t)
    have op : IsOpen (f ⁻¹' U) := hu.preimage (A.cylinder.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨t,ht,ne⟩:= (dense_iff_inter_open.mp (dense_compl_singleton (0:ℝ))) (f ⁻¹' U) op ⟨0,hx⟩
    refine ⟨f t,ht,?_⟩
    rintro ⟨w,eqn⟩
    have inj := (A.annulus.symm.toOpenPartialHomeomorph.isOpenEmbedding A.full).injective
    have eqn' : A.cylinder (w,0)=A.cylinder (z,t) := eqn
    exact ne ((congrArg Prod.snd (inj eqn')).symm)
  · exact ⟨x,hx,h⟩

theorem Site.common_point (D : List (Site S)) : ∃ q : S.carrier, ∀ A∈D,q∉range (AnnularCut.core A.cylinder) := by
  have dens : Dense {q : S.carrier | ∀ A∈D,q∉range (AnnularCut.core A.cylinder)} := by
    induction D with
    | nil => simpa using (dense_univ : Dense (univ : Set S.carrier))
    | cons A l ih =>
      have ho := (isCompact_range (AnnularCut.core A.cylinder).continuous).isClosed.isOpen_compl
      have hd := (Site.dense_off_core A).inter_of_isOpen_left ih ho
      convert hd using 1
      ext q
      simp only [mem_setOf_eq,List.mem_cons,forall_eq_or_imp,mem_inter_iff,mem_compl_iff]
  exact dens.nonempty

/-- Choose one point for a finite set of marked surgeries, and narrow
every band separately without changing any oriented circle. -/
theorem Site.common_outside (D : List (Site S)) :
    ∃ q : S.carrier, ∀ A∈D, ∃ (r : ℝ) (hr : 0<r),
      q∉AnnularCut.removed (A.scale r hr).cylinder A.cutoff.d ∧
      AnnularCut.core (A.scale r hr).cylinder=AnnularCut.core A.cylinder := by
  obtain ⟨q,clear⟩:=Site.common_point D
  refine ⟨q,fun A ha => ?_⟩
  obtain ⟨r,hr,dis⟩:=A.scale_avoid (isCompact_singleton (x:=q)) (Set.disjoint_singleton_left.mpr (clear A ha))
  exact ⟨r,hr,Set.disjoint_singleton_left.mp dis,A.scale_core r hr⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.dense_off_core
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.common_outside
