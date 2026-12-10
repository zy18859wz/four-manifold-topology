import EmbeddedSurfaces.Geometry.SeedLevelOrbitFlow
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Time is a smooth local coordinate on every regular joint-level component. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit

private theorem scalar_chart {f : ℝ → ℝ} {U : Set ℝ} {t : ℝ} (op : IsOpen U) (ht : t ∈ U)
    (smooth : ∀ v ∈ U, ContDiffAt ℝ ∞ f v) (nz : ∀ v ∈ U, deriv f v ≠ 0) :
    ∃ d : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      t ∈ d.source ∧ EqOn f d d.source ∧ d.source ⊆ U := by
  let fd (v : ℝ) (hv : v ∈ U) := ((smooth v hv).differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (nz v hv)
  let strong := (smooth t ht).hasStrictFDerivAt (fd t ht) (by simp)
  let e := strong.toOpenPartialHomeomorph f
  let m := e.restr U
  have src : m.source = e.source ∩ U := by simp [m,op.interior_eq]
  let d : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞ :=
    { toPartialEquiv := m.toPartialEquiv
      open_source := m.open_source
      open_target := m.open_target
      contMDiffOn_toFun := fun v h => (smooth v ((src ▸ h).2)).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro y hy
        have hv := m.map_target hy
        rw [src] at hv
        have hy' : y ∈ e.target := (m.right_inv hy) ▸ e.map_source hv.1
        exact (e.contDiffAt_symm hy' (fd _ hv.2) (smooth _ hv.2)).contMDiffAt.contMDiffWithinAt }
  exact ⟨d,src.symm ▸ ⟨strong.mem_toOpenPartialHomeomorph_source,ht⟩,fun _ _ => rfl,
    fun _ h => (src ▸ h).2⟩

theorem localDiffeomorph {g : ℕ} (D : Data g) (p : D.Curve) :
    IsLocalDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (orbit D p) := by
  intro t
  let u := trajectory D p.val
  let q := orbit D p t
  let c := adaptedAt D q
  let U := u ⁻¹' c.e.source
  have op : IsOpen U := c.e.open_source.preimage (smooth_trajectory D _).continuous
  have ht : t ∈ U := in_adaptedAt D q
  let f := fun v => (c.e (u v)).1
  have hf (v : ℝ) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    contDiffAt_fst.comp v ((c.smooth.contDiffAt (c.e.open_source.mem_nhds hv)).comp v
      (smooth_trajectory D _).contDiffAt)
  have coord (v : ℝ) : (f v, (0 : Plane)) = c.e (u v) :=
    Prod.ext rfl ((c.last _).trans ((conserved D _ v).trans p.property)).symm
  have nz (v : ℝ) (hv : v ∈ U) : deriv f v ≠ 0 := by
    intro vanish
    let recov := fun x : ℝ => c.e.symm (x,(0 : Plane))
    have hy : (f v, (0 : Plane)) ∈ c.e.target := coord v ▸ c.e.map_source hv
    have hs : ContDiffAt ℝ ∞ recov (f v) :=
      (c.inverse_smooth.contDiffAt (c.e.open_target.mem_nhds hy)).comp (f v) (g:=c.e.symm) (f:=fun x:ℝ => (x,(0:Plane))) (contDiffAt_id.prodMk contDiffAt_const)
    have recover : u =ᶠ[𝓝 v] recov ∘ f := by
      filter_upwards [op.mem_nhds hv] with w hw
      change u w = c.e.symm (f w,0)
      rw [coord,c.e.left_inv hw]
    have hd : HasDerivAt f 0 v := vanish ▸ ((hf v hv).differentiableAt (by simp)).hasDerivAt
    have hz := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd).congr_of_eventuallyEq recover
    exact field_regular D (orbit D p v) ((trajectory_derivative D _ v).deriv.symm.trans (by simpa using hz.deriv))
  obtain ⟨d,dt,df,dU⟩ := scalar_chart op ht hf nz
  let m := c.chart q
  have atlas : m ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℝ) ∞ D.Curve :=
    IsManifold.subset_maximalAtlas (mem_range_self q)
  let sc : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) D.Curve ℝ ∞ :=
    { toPartialEquiv := m.toPartialEquiv
      open_source := m.open_source
      open_target := m.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas atlas
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas atlas }
  have eval (v : ℝ) (hv : v ∈ d.source) : d v = m (orbit D p v) := (df hv).symm
  refine ⟨d.trans sc.symm,⟨dt,?_⟩,?_⟩
  · change d t ∈ m.target
    rw [eval t dt]
    exact m.map_source ht
  · intro v hv
    change orbit D p v = m.symm (d v)
    rw [eval v hv.1,m.left_inv (dU hv.1)]

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.localDiffeomorph
