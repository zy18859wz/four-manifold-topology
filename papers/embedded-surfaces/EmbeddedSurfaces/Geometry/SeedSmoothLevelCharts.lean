import EmbeddedSurfaces.Geometry.SeedSmoothLevel
import EmbeddedSurfaces.Geometry.SeedAtlas

/-! Intrinsic smooth structure of regular intersections on the polynomial seed. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel

/-- A smooth scalar function whose zero restriction to the seed is regular. -/
structure Data (g : ℕ) where
  f : Space → ℝ
  smooth : ContDiff ℝ ∞ f
  regular : Regular g f

def Data.pair {g : ℕ} (D : Data g) (p : Space) : Plane := (level g p, D.f p)
def Data.locus {g : ℕ} (D : Data g) : Set Space := {p | D.pair p=0}
abbrev Data.Curve {g : ℕ} (D : Data g) := ↥D.locus

theorem Data.smooth_pair {g : ℕ} (D : Data g) : ContDiff ℝ ∞ D.pair := (level_smooth g).prodMk D.smooth

private theorem surj_pair {L M : Space →L[ℝ] ℝ} (hL : Surjective L) (hM : ∀ t : ℝ, M≠t • L) :
    Surjective (L.prod M) := by
  obtain ⟨u,hu⟩ := hL 1
  obtain ⟨v,hv,hv'⟩ : ∃ v, L v=0 ∧ M v≠0 := by
    by_contra! h
    apply hM (M u)
    apply ContinuousLinearMap.ext
    intro w
    have a := h (w-(L w) • u) (by simp [hu])
    simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at a
    simpa [mul_comm] using a
  rintro ⟨a,b⟩
  refine ⟨a • u + ((b-a*M u)/M v) • v,Prod.ext ?_ ?_⟩
  · simp [hu,hv]
  · simp [hv']

theorem Data.surjective {g : ℕ} (D : Data g) (p : D.Curve) : Surjective (fderiv ℝ D.pair p.val) := by
  have hl : level g p.val=0 := congrArg Prod.fst p.property
  have hf : D.f p.val=0 := congrArg Prod.snd p.property
  have dd := ((level_smooth g).differentiable (by simp) p.val).hasFDerivAt.prodMk
    ((D.smooth.differentiable (by simp) p.val).hasFDerivAt)
  rw [show fderiv ℝ D.pair p.val=_ from dd.fderiv]
  exact surj_pair (differential_surjective g p.val hl) (D.regular p.val hl hf)

/-- An ambient chart whose last coordinate is the defining height. -/
structure Adapted {g : ℕ} (D : Data g) where
  e : OpenPartialHomeomorph Space (ℝ × Plane)
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse_smooth : ContDiffOn ℝ ∞ e.symm e.target
  last : ∀ q, (e q).2 = D.pair q

private theorem kernel_rank {L : Space →L[ℝ] Plane} (hr : Surjective L) :
    Module.finrank ℝ L.ker = Module.finrank ℝ ℝ := by
  have ht : L.range = ⊤ := LinearMap.range_eq_top.mpr hr
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ L.range + Module.finrank ℝ L.ker = Module.finrank ℝ Space at h
  rw [ht] at h
  simp [Space,Plane,Module.finrank_prod] at h ⊢
  omega

private theorem adapted_exists {g : ℕ} (D : Data g) (p : D.Curve) : ∃ c : Adapted D, p.val ∈ c.e.source := by
  let f := D.pair
  let L := fderiv ℝ f p.val
  have hsur : Surjective L := D.surjective p
  have ht : L.range = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hdiff : HasStrictFDerivAt f L p.val :=
    D.smooth_pair.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hk : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let φ := hdiff.implicitFunctionDataOfComplemented f L ht hk
  let e := φ.toOpenPartialHomeomorph
  have hF : ContDiff ℝ ∞ φ.prodFun := by
    change ContDiff ℝ ∞ (fun x => (f x, hk.choose (x-p.val)))
    exact D.smooth_pair.prodMk (hk.choose.contDiff.comp (contDiff_id.sub contDiff_const))
  let U := {q | (fderiv ℝ φ.prodFun q).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hF.continuous_fderiv (by simp))
  let d := e.restr U
  have hdsource : d.source = e.source ∩ U := by simp [d,hU.interior_eq]
  have hdinv : ContDiffOn ℝ ∞ d.symm d.target := by
    intro q hq
    have hz := d.map_target hq
    rw [hdsource] at hz
    obtain ⟨A,hA⟩ := hz.2
    have hq' : q ∈ e.target := by
      have hh : e (d.symm q) = q := d.right_inv hq
      exact hh ▸ e.map_source hz.1
    have hder : HasFDerivAt e (A : Space →L[ℝ] Plane × L.ker) (d.symm q) := by
      rw [hA]; exact (hF.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hq' hder hF.contDiffAt).contDiffWithinAt
  let K : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (kernel_rank hsur)
  let J : (Plane × L.ker) ≃L[ℝ] (ℝ × Plane) :=
    (ContinuousLinearEquiv.prodComm ℝ Plane L.ker).trans (K.prodCongr (.refl ℝ Plane))
  let c := d.trans J.toHomeomorph.toOpenPartialHomeomorph
  have hm : p.val ∈ d.source := by
    rw [hdsource]; exact ⟨φ.pt_mem_toOpenPartialHomeomorph_source,φ.isInvertible_fderiv_prodFun⟩
  refine ⟨⟨c,?_,?_,fun _ => rfl⟩,?_⟩
  · exact (J.contDiff.comp hF).contDiffOn
  · apply hdinv.comp (J.symm.contDiff.contDiffOn)
    exact inter_subset_right
  · exact ⟨hm,mem_univ _⟩

def adaptedAt {g : ℕ} (D : Data g) (p : D.Curve) : Adapted D := (adapted_exists D p).choose
theorem in_adaptedAt {g : ℕ} (D : Data g) (p : D.Curve) : p.val ∈ (adaptedAt D p).e.source :=
  (adapted_exists D p).choose_spec

namespace Adapted
variable {g : ℕ} {D : Data g} (c : Adapted D)

private def lift (u : ℝ) (hu : (u,0) ∈ c.e.target) : D.Curve :=
  ⟨c.e.symm (u,0),by
    change D.pair _ = 0
    rw [← c.last,c.e.right_inv hu]⟩

/-- Restriction to the zero level. The fallback value is used outside the
inverse chart's open domain. -/
def chart (b : D.Curve) : OpenPartialHomeomorph (D.Curve) (ℝ) := by
  classical
  exact {
    toFun := fun p => (c.e p.val).1
    invFun := fun u => if hu : (u,0) ∈ c.e.target then c.lift u hu else b
    source := Subtype.val ⁻¹' c.e.source
    target := (fun u => (u,(0:Plane))) ⁻¹' c.e.target
    map_source' := by
      intro p hp
      change ((c.e p.val).1,0) ∈ c.e.target
      have hh : (c.e p.val).2 = 0 := (c.last p.val).trans p.property
      simpa [←hh] using c.e.map_source hp
    map_target' := by
      intro u hu
      change (u,0) ∈ c.e.target at hu
      simp only [dite_eq_left hu]
      exact c.e.map_target hu
    left_inv' := by
      intro p hp
      have h : ((c.e p.val).1,0) = c.e p.val := Prod.ext rfl ((c.last p.val).trans p.property).symm
      have hmem : ((c.e p.val).1,0) ∈ c.e.target := h ▸ c.e.map_source hp
      rw [dite_eq_left hmem]
      apply Subtype.ext
      change c.e.symm ((c.e p.val).1,0) = _
      rw [h,c.e.left_inv hp]
    right_inv' := by
      intro u hu
      change (u,0) ∈ c.e.target at hu
      simp only [dite_eq_left hu]
      exact congrArg Prod.fst (c.e.right_inv hu)
    open_source := c.e.open_source.preimage continuous_subtype_val
    open_target := c.e.open_target.preimage (continuous_id.prodMk continuous_const)
    continuousOn_toFun := continuous_fst.comp_continuousOn (c.e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      refine (c.e.symm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h)).congr ?_
      intro u hu
      change (u,0) ∈ c.e.target at hu
      simp [hu,lift] }

@[simp] theorem chart_source (b : D.Curve) : (c.chart b).source = Subtype.val ⁻¹' c.e.source := rfl
@[simp] theorem chart_target (b : D.Curve) :
    (c.chart b).target = (fun u => (u,(0:Plane))) ⁻¹' c.e.target := rfl
@[simp] theorem chart_forward (b p : D.Curve) : c.chart b p = (c.e p.val).1 := rfl

theorem chart_inverse (b : D.Curve) {u : ℝ} (h : u ∈ (c.chart b).target) :
    ((c.chart b).symm u).val = c.e.symm (u,0) := by
  classical
  change (u,0) ∈ c.e.target at h
  simp [chart,lift,h]

end Adapted

instance charts {g : ℕ} (D : Data g) : ChartedSpace (ℝ) (D.Curve) where
  chartAt p := (adaptedAt D p).chart p
  atlas := range fun p : D.Curve => (adaptedAt D p).chart p
  mem_chart_source p := in_adaptedAt D p
  chart_mem_atlas p := mem_range_self p

instance manifold {g : ℕ} (D : Data g) : IsManifold 𝓘(ℝ,ℝ) ∞ (D.Curve) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let a := adaptedAt D p
  let b := adaptedAt D q
  let S := ((a.chart p).symm.trans (b.chart q)).source
  have hi : MapsTo (fun u : ℝ => (u,(0:Plane))) S a.e.target := fun _ h => h.1
  have hj : MapsTo (fun u : ℝ => a.e.symm (u,0)) S b.e.source := by
    intro u hu
    change a.e.symm (u,0) ∈ b.e.source
    rw [← a.chart_inverse p hu.1]
    exact hu.2
  have h := contDiff_fst.contDiffOn.comp (b.smooth.comp (a.inverse_smooth.comp
    ((contDiff_id.prodMk contDiff_const).contDiffOn) hi) hj) (by exact mapsTo_univ _ _)
  change ContDiffOn ℝ ∞ _ (_ ∩ range _)
  apply (h.mono (show S ∩ range 𝓘(ℝ,ℝ) ⊆ S from inter_subset_left)).congr
  intro u hu
  change b.chart q ((a.chart p).symm u) = _
  rw [b.chart_forward,a.chart_inverse p hu.1.1]
  rfl


/-- The joint level with its intrinsic one-dimensional charts is a smooth
embedded submanifold in the original affine three-space. -/
theorem affine_embedding {g : ℕ} (D : Data g) :
    IsSmoothEmbedding 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) ∞ (Subtype.val : D.Curve → Space) := by
  refine ⟨⟨Plane,inferInstance,inferInstance,?_⟩,Topology.IsEmbedding.subtypeVal⟩
  intro p
  let c := adaptedAt D p
  let J : (ℝ × Plane) ≃L[ℝ] Space := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Space,Plane,Module.finrank_prod])
  let b := c.e.trans J.toHomeomorph.toOpenPartialHomeomorph
  apply IsImmersionAtOfComplement.mk_of_charts J (c.chart p) b (in_adaptedAt D p)
    ⟨in_adaptedAt D p,mem_univ _⟩ (IsManifold.subset_maximalAtlas (mem_range_self p))
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (J.contDiff.comp_contDiffOn (c.smooth.mono inter_subset_left)).contMDiffOn
    · exact (c.inverse_smooth.comp (J.symm.contDiff.contDiffOn) inter_subset_right).contMDiffOn
  · intro x hx; exact ⟨hx,mem_univ _⟩
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have ht : u ∈ (c.chart p).target := hu.1
    change J (c.e (((c.chart p).symm u).val)) = J (u,0)
    rw [c.chart_inverse p ht, c.e.right_inv ht]


instance compact {g : ℕ} (D : Data g) : CompactSpace D.Curve := by
  apply isCompact_iff_compactSpace.mp
  have h : {p | D.pair p=0}=surface g ∩ D.f ⁻¹' {0} := by
    ext p
    exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
  change IsCompact {p | D.pair p=0}
  rw [h]
  exact (surface_compact g).inter_right (isClosed_singleton.preimage D.smooth.continuous)

/-- There are finitely many connected components of the whole regular zero set. -/
theorem finite_components {g : ℕ} (D : Data g) : Finite (ConnectedComponents D.Curve) := by
  let : LocallyConnectedSpace D.Curve := ChartedSpace.locallyConnectedSpace ℝ D.Curve
  exact finite_of_compact_of_discrete

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.affine_embedding
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.finite_components
