import EmbeddedSurfaces.Geometry.LocalProductTube
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth product tubular chart from coordinates that are locally invertible
along the zero section of a compact base. A single radial compression works
over the whole base and preserves the zero section pointwise. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.ProductTube
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
variable {S X : Type} [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace X] [ChartedSpace H' X]
local notation "SM" => I.prod 𝓘(ℝ,ℂ)
private def compression (r : ℝ) : OpenPartialHomeomorph (S × ℂ) (S × ℂ) :=
  (OpenPartialHomeomorph.refl S).prod (OpenPartialHomeomorph.univBall (0:ℂ) r)

private theorem compression_full (r : ℝ) : (compression (S:=S) r).source=univ := by simp [compression]
private theorem compression_image {r : ℝ} (hr : 0<r) :
    (compression (S:=S) r).target=(univ : Set S) ×ˢ Metric.ball (0:ℂ) r := by
  simp [compression,OpenPartialHomeomorph.univBall_target _ hr]

private def smoothCompression (r : ℝ) (hr : 0<r) : PartialDiffeomorph SM SM (S × ℂ) (S × ℂ) ∞ where
  toPartialEquiv := (compression r).toPartialEquiv
  open_source := (compression r).open_source
  open_target := (compression r).open_target
  contMDiffOn_toFun := (contMDiff_fst.prodMk
    (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)).contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    change x ∈ (compression r).target at hx
    rw [compression_image hr] at hx
    have second : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univBall (0:ℂ) r).symm x.2 :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds hx.2)
    exact (contMDiffAt_fst.prodMk (second.contMDiffAt.comp x contMDiffAt_snd)).contMDiffWithinAt

private theorem inverse_of_local {f : S → X} (K : ProductTube f)
    (loc : IsLocalDiffeomorph SM J ∞ K.chart) : ContMDiffOn J SM ∞ K.chart.symm K.chart.target := by
  intro y hy
  let x := K.chart.symm y
  have atx := loc x
  have val : K.chart x=y := K.chart.right_inv hy
  have near : K.chart.symm =ᶠ[𝓝 y] atx.localInverse := by
    filter_upwards [K.chart.open_target.mem_nhds hy, val ▸ atx.localInverse_open_source.mem_nhds atx.localInverse_mem_source] with z hz hz'
    apply (K.chart.isOpenEmbedding K.full).injective
    exact (K.chart.right_inv hz).trans (atx.localInverse_right_inv hz').symm
  have inv : ContMDiffAt J SM ∞ atx.localInverse y := val ▸ atx.contMDiffAt_localInverse
  exact (inv.congr_of_eventuallyEq near).contMDiffWithinAt

variable [CompactSpace S] [Nonempty S] [T2Space X]
variable (f : S → X) (φ : S × ℂ → X) (hf : Injective f) (zero : ∀ x, φ (x,0)=f x)
variable (loc : ∀ x, IsLocalDiffeomorphAt (I.prod 𝓘(ℝ,ℂ)) J ∞ φ (x,0))

include hf zero loc in
/-- In the resulting smooth tube the radial parameter is compressed into one
fixed ball. Its forward and inverse coordinates are smooth on their domains. -/
theorem smooth_of_germ_radial :
    ∃ (r : ℝ) (K : ProductTube f), 0<r ∧
      (∀ x z, K.chart (x,z)=φ (x,OpenPartialHomeomorph.univBall (0:ℂ) r z)) ∧
      ContMDiff SM J ∞ K.chart ∧ ContMDiffOn J SM ∞ K.chart.symm K.chart.target := by
  let Z := (univ : Set S) ×ˢ ({0} : Set ℂ)
  let U := {x | IsLocalDiffeomorphAt SM J ∞ φ x}
  have openU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,hx,eq⟩
    exact mem_of_superset (e.open_source.mem_nhds hx) (fun y hy => ⟨e,hy,eq⟩)
  have core : Z ⊆ U := by
    rintro ⟨x,z⟩ ⟨_,hz⟩
    obtain rfl : z=0 := hz
    exact loc x
  have topological : IsLocalHomeomorphOn φ Z :=
    (show IsLocalDiffeomorphOn SM J ∞ φ Z from fun x => core x.property).isLocalHomeomorphOn
  obtain ⟨a,ha,inj,_⟩ := local_width f φ hf zero topological
  obtain ⟨A,W,_,hW,hA,hW₀,sub⟩ := generalized_tube_lemma (isCompact_univ (X:=S)) (isCompact_singleton (x:=(0:ℂ))) openU core
  obtain ⟨b,hb,hbW⟩ := Metric.isOpen_iff.mp hW 0 (hW₀ (mem_singleton _))
  let r := min a b
  have hr : 0<r := lt_min ha hb
  let C := compression (S:=S) r
  let Cₛ := smoothCompression (S:=S) I r hr
  have small (x : S × ℂ) : C x ∈ (univ : Set S) ×ˢ Metric.ball (0:ℂ) r :=
    compression_image (S:=S) hr ▸ C.map_source (compression_full (S:=S) r ▸ mem_univ x)
  have into (x : S × ℂ) : C x ∈ U := sub ⟨hA (mem_univ _),hbW ((Metric.ball_subset_ball (min_le_right a b)) (small x).2)⟩
  have rad (x) : IsLocalDiffeomorphAt SM SM ∞ C x :=
    ⟨Cₛ,compression_full (S:=S) r ▸ mem_univ x,eqOn_refl _ _⟩
  have good : IsLocalDiffeomorph SM J ∞ (φ ∘ C) := fun x =>
    (rad x).comp J X (into x)
  have embed : IsOpenEmbedding (φ ∘ C) := good.isLocalHomeomorph.isOpenEmbedding_of_injective (fun x y eq =>
    (C.isOpenEmbedding (compression_full r)).injective
      (inj ⟨mem_univ _, Metric.ball_subset_ball (min_le_left a b) (small x).2⟩
        ⟨mem_univ _, Metric.ball_subset_ball (min_le_left a b) (small y).2⟩ eq))
  let K : ProductTube f := {
    chart := embed.toOpenPartialHomeomorph _
    full := by simp
    zero := fun x => by
      change φ (x, OpenPartialHomeomorph.univBall (0:ℂ) r 0)=_
      rw [OpenPartialHomeomorph.univBall_apply_zero,zero] }
  exact ⟨r,K,hr,fun _ _ => rfl,good.contMDiff,inverse_of_local I J K good⟩

include hf zero loc in
theorem smooth_of_germ : ∃ K : ProductTube f,
    ContMDiff SM J ∞ K.chart ∧ ContMDiffOn J SM ∞ K.chart.symm K.chart.target := by
  obtain ⟨_,K,_,_,h,k⟩ := smooth_of_germ_radial I J f φ hf zero loc
  exact ⟨K,h,k⟩

theorem shrink_smooth {f : S → X} (D : ProductTube f)
    (diff : ∀ x, IsLocalDiffeomorphAt SM J ∞ D.chart (x,0)) :
    ∃ (r : ℝ) (K : ProductTube f), 0<r ∧
      (∀ x z, K.chart (x,z)=D.chart (x,OpenPartialHomeomorph.univBall (0:ℂ) r z)) ∧
      ContMDiff SM J ∞ K.chart ∧ ContMDiffOn J SM ∞ K.chart.symm K.chart.target := by
  apply smooth_of_germ_radial I J f D.chart _ D.zero diff
  intro x y h
  exact congrArg Prod.fst ((D.chart.isOpenEmbedding D.full).injective ((D.zero x).trans (h.trans (D.zero y).symm)))

end EmbeddedSurfaces.Geometry.ProductTube
#print axioms EmbeddedSurfaces.Geometry.ProductTube.smooth_of_germ_radial
#print axioms EmbeddedSurfaces.Geometry.ProductTube.smooth_of_germ
#print axioms EmbeddedSurfaces.Geometry.ProductTube.shrink_smooth
