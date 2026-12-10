import EmbeddedSurfaces.Geometry.SeedRegular
import EmbeddedSurfaces.Geometry.SeedConnected
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Actual smooth atlas of the regular equatorial level surface. A local
ambient diffeomorphism has level as its last coordinate. Its restriction to
the level is the intrinsic chart, so chart changes are smooth. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed

/-- An ambient chart whose last coordinate is the defining height. -/
structure Adapted (g : ℕ) where
  e : OpenPartialHomeomorph Space (Euclid 2 × ℝ)
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse_smooth : ContDiffOn ℝ ∞ e.symm e.target
  last : ∀ q, (e q).2 = level g q

private theorem kernel_rank {L : Space →L[ℝ] ℝ} (hr : Surjective L) :
    Module.finrank ℝ L.ker = Module.finrank ℝ (Euclid 2) := by
  have ht : L.range = ⊤ := LinearMap.range_eq_top.mpr hr
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ L.range + Module.finrank ℝ L.ker = Module.finrank ℝ Space at h
  rw [ht] at h
  simpa [Space,Module.finrank_prod,finrank_euclideanSpace_fin] using (show Module.finrank ℝ L.ker = 2 by
    simp [Space,Module.finrank_prod] at h
    exact Nat.add_left_cancel (n := 1) h)

private theorem adapted_exists (g : ℕ) (p : surface g) : ∃ c : Adapted g, p.val ∈ c.e.source := by
  let f := level g
  let L := fderiv ℝ f p.val
  have hsur : Surjective L := differential_surjective g p.val p.property
  have ht : L.range = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hdiff : HasStrictFDerivAt f L p.val :=
    (level_smooth g).contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hk : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let φ := hdiff.implicitFunctionDataOfComplemented f L ht hk
  let e := φ.toOpenPartialHomeomorph
  have hF : ContDiff ℝ ∞ φ.prodFun := by
    change ContDiff ℝ ∞ (fun x => (f x, hk.choose (x-p.val)))
    exact (level_smooth g).prodMk (hk.choose.contDiff.comp (contDiff_id.sub contDiff_const))
  let U := {q | (fderiv ℝ φ.prodFun q).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hF.continuous_fderiv (by simp))
  let d := e.restr U
  have hdsource : d.source = e.source ∩ U := by simp [d,OpenPartialHomeomorph.restr_source,hU.interior_eq]
  have hdinv : ContDiffOn ℝ ∞ d.symm d.target := by
    intro q hq
    have hz := d.map_target hq
    rw [hdsource] at hz
    obtain ⟨A,hA⟩ := hz.2
    have hq' : q ∈ e.target := by
      have hh : e (d.symm q) = q := d.right_inv hq
      exact hh ▸ e.map_source hz.1
    have hder : HasFDerivAt e (A : Space →L[ℝ] ℝ × L.ker) (d.symm q) := by
      rw [hA]; exact (hF.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hq' hder hF.contDiffAt).contDiffWithinAt
  let K : L.ker ≃L[ℝ] Euclid 2 := ContinuousLinearEquiv.ofFinrankEq (kernel_rank hsur)
  let J : (ℝ × L.ker) ≃L[ℝ] (Euclid 2 × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ L.ker).trans (K.prodCongr (.refl ℝ ℝ))
  let c := d.trans J.toHomeomorph.toOpenPartialHomeomorph
  have hm : p.val ∈ d.source := by
    rw [hdsource]; exact ⟨φ.pt_mem_toOpenPartialHomeomorph_source,φ.isInvertible_fderiv_prodFun⟩
  refine ⟨⟨c,?_,?_,fun _ => rfl⟩,?_⟩
  · exact (J.contDiff.comp hF).contDiffOn
  · apply hdinv.comp (J.symm.contDiff.contDiffOn)
    exact inter_subset_right
  · exact ⟨hm,mem_univ _⟩

def adaptedAt (g : ℕ) (p : surface g) : Adapted g := (adapted_exists g p).choose
theorem in_adaptedAt (g : ℕ) (p : surface g) : p.val ∈ (adaptedAt g p).e.source :=
  (adapted_exists g p).choose_spec

namespace Adapted
variable {g : ℕ} (c : Adapted g)

private def lift (u : Euclid 2) (hu : (u,0) ∈ c.e.target) : surface g :=
  ⟨c.e.symm (u,0),by
    change level g _ = 0
    rw [← c.last,c.e.right_inv hu]⟩

/-- Restriction to the zero level. The fallback value is used outside the
inverse chart's open domain. -/
def chart (b : surface g) : OpenPartialHomeomorph (surface g) (Euclid 2) := by
  classical
  exact {
    toFun := fun p => (c.e p.val).1
    invFun := fun u => if hu : (u,0) ∈ c.e.target then c.lift u hu else b
    source := Subtype.val ⁻¹' c.e.source
    target := (fun u => (u,(0:ℝ))) ⁻¹' c.e.target
    map_source' := by
      intro p hp
      change ((c.e p.val).1,0) ∈ c.e.target
      have hh : (c.e p.val).2 = 0 := (c.last p.val).trans p.property
      simpa [←hh] using c.e.map_source hp
    map_target' := by
      intro u hu
      change (u,0) ∈ c.e.target at hu
      simp only [dif_pos hu]
      exact c.e.map_target hu
    left_inv' := by
      intro p hp
      have h : ((c.e p.val).1,0) = c.e p.val := Prod.ext rfl ((c.last p.val).trans p.property).symm
      have hmem : ((c.e p.val).1,0) ∈ c.e.target := h ▸ c.e.map_source hp
      rw [dif_pos hmem]
      apply Subtype.ext
      change c.e.symm ((c.e p.val).1,0) = _
      rw [h,c.e.left_inv hp]
    right_inv' := by
      intro u hu
      change (u,0) ∈ c.e.target at hu
      simp only [dif_pos hu]
      exact congrArg Prod.fst (c.e.right_inv hu)
    open_source := c.e.open_source.preimage continuous_subtype_val
    open_target := c.e.open_target.preimage (continuous_id.prodMk continuous_const)
    continuousOn_toFun := continuous_fst.comp_continuousOn (c.e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      refine (c.e.symm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h)).congr ?_
      intro u hu
      change (u,0) ∈ c.e.target at hu
      simp [dif_pos hu,lift] }

@[simp] theorem chart_source (b : surface g) : (c.chart b).source = Subtype.val ⁻¹' c.e.source := rfl
@[simp] theorem chart_target (b : surface g) :
    (c.chart b).target = (fun u => (u,(0:ℝ))) ⁻¹' c.e.target := rfl
@[simp] theorem chart_forward (b p : surface g) : c.chart b p = (c.e p.val).1 := rfl

theorem chart_inverse (b : surface g) {u : Euclid 2} (h : u ∈ (c.chart b).target) :
    ((c.chart b).symm u).val = c.e.symm (u,0) := by
  classical
  change (u,0) ∈ c.e.target at h
  simp [chart,lift,dif_pos h]

end Adapted

instance surfaceCharts (g : ℕ) : ChartedSpace (Euclid 2) (surface g) where
  chartAt p := (adaptedAt g p).chart p
  atlas := range fun p : surface g => (adaptedAt g p).chart p
  mem_chart_source p := in_adaptedAt g p
  chart_mem_atlas p := mem_range_self p

instance surfaceSmooth (g : ℕ) : IsManifold (𝓡 2) ∞ (surface g) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let a := adaptedAt g p
  let b := adaptedAt g q
  let S := ((a.chart p).symm.trans (b.chart q)).source
  have hi : MapsTo (fun u : Euclid 2 => (u,(0:ℝ))) S a.e.target := fun _ h => h.1
  have hj : MapsTo (fun u : Euclid 2 => a.e.symm (u,0)) S b.e.source := by
    intro u hu
    change a.e.symm (u,0) ∈ b.e.source
    rw [← a.chart_inverse p hu.1]
    exact hu.2
  have h := contDiff_fst.contDiffOn.comp (b.smooth.comp (a.inverse_smooth.comp
    ((contDiff_id.prodMk contDiff_const).contDiffOn) hi) hj) (by exact mapsTo_univ _ _)
  change ContDiffOn ℝ ∞ _ (_ ∩ range _)
  apply (h.mono (show S ∩ range (𝓡 2) ⊆ S from inter_subset_left)).congr
  intro u hu
  change b.chart q ((a.chart p).symm u) = _
  rw [b.chart_forward,a.chart_inverse p hu.1.1]
  rfl


instance surfaceCompact (g : ℕ) : CompactSpace (surface g) := isCompact_iff_compactSpace.mp (surface_compact g)
instance surfacePathConnected (g : ℕ) : PathConnectedSpace (surface g) :=
  isPathConnected_iff_pathConnectedSpace.mp (surface_pathConnected g)

/-- The level surface with its intrinsic two-dimensional charts is a smooth
embedded submanifold in the original affine three-space. -/
theorem affine_embedding (g : ℕ) :
    IsSmoothEmbedding (𝓡 2) 𝓘(ℝ,Space) ∞ (Subtype.val : surface g → Space) := by
  refine ⟨⟨ℝ,inferInstance,inferInstance,?_⟩,Topology.IsEmbedding.subtypeVal⟩
  intro p
  let c := adaptedAt g p
  let J : (Euclid 2 × ℝ) ≃L[ℝ] Space := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Space,Module.finrank_prod,finrank_euclideanSpace_fin])
  let b := c.e.trans J.toHomeomorph.toOpenPartialHomeomorph
  apply IsImmersionAtOfComplement.mk_of_charts J (c.chart p) b (in_adaptedAt g p)
    ⟨in_adaptedAt g p,mem_univ _⟩ (IsManifold.subset_maximalAtlas (mem_range_self p))
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (J.contDiff.comp_contDiffOn (c.smooth.mono inter_subset_left)).contMDiffOn
    · exact (c.inverse_smooth.comp (J.symm.contDiff.contDiffOn) inter_subset_right).contMDiffOn
  · intro x hx; exact ⟨hx,mem_univ _⟩
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have ht : u ∈ (c.chart p).target := hu.1
    change J (c.e (((c.chart p).symm u).val)) = J (u,0)
    rw [c.chart_inverse p ht, c.e.right_inv ht]

end EmbeddedSurfaces.Geometry.Seed
