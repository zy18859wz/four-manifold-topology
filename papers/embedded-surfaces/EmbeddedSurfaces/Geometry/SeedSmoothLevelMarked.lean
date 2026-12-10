import EmbeddedSurfaces.Geometry.SeedSmoothLevelSeparator
import EmbeddedSurfaces.Geometry.SeedSmoothLevelBicollar
import EmbeddedSurfaces.Geometry.SeedBoundaryCircles

/-! A two-sided, smooth, compact separating curve and its full bicollar in an
arbitrarily narrow neighborhood of the middle of the actual marked wall. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 700000
attribute [local irreducible] EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel
private abbrev RM := 𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)

/-- Compactness controls the whole small scalar band, including every
component. No points with small absolute height can persist outside a
neighborhood of the full zero set. -/
theorem small_band {g : ℕ} (D : Data g) (U : Set (surface g)) (openU : IsOpen U)
    (zeros : ∀ p, toSurface D p∈U) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x : surface g, |D.f x.val|<δ → x∈U := by
  let F : surface g → ℝ := fun x => D.f x.val
  let K := F '' Uᶜ
  have closedK : IsClosed K := (openU.isClosed_compl.isCompact.image (D.smooth.continuous.comp continuous_subtype_val)).isClosed
  have off : (0:ℝ)∈Kᶜ := by
    rintro ⟨x,hx,hf⟩
    exact hx (zeros (⟨x.val,Prod.ext x.property hf⟩:D.Curve))
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp closedK.isOpen_compl 0 off
  refine ⟨δ,hδ,fun x hx => ?_⟩
  by_contra h
  exact ball (show F x∈Metric.ball 0 δ by simpa [F,Real.dist_eq] using hx) ⟨x,h,rfl⟩

/-- For every positive genus there is such a smooth bicollar in *any*
prescribed middle strip. Its core meets every full product interval. A full
two-sided band of the smooth scalar function lies in the collar target. -/
theorem marked_bicollar (g : ℕ) (hg : 0<g) {ε : ℝ} (hε : 0<ε) (thin : ε<1/2) :
    ∃ (D : Data g) (r δ : ℝ) (A : PartialDiffeomorph RM (𝓡 2) (D.Curve × ℝ) (surface g) ∞),
      0<r ∧ 0<δ ∧ Nonempty D.Curve ∧ A.source=univ ∧
      (∀ p, A (p,0)=toSurface D p) ∧
      (∀ p t, D.f (A (p,t)).val=OpenPartialHomeomorph.univBall (0:ℝ) r t) ∧
      (∀ x∈A.target, |markedHeight g x|<ε ∧ (PageBoundary.surfaceEquiv g x).val.1∈PageBoundary.perimeter g) ∧
      (∀ x : surface g, |D.f x.val|<δ → x∈A.target) ∧
      (∀ x : surface g, dist (D.f x.val) (markedHeight g x)<ε) ∧
      (∀ x : surface g, (PageBoundary.surfaceEquiv g x).val.2=0 → D.f x.val<0) ∧
      (∀ x : surface g, (PageBoundary.surfaceEquiv g x).val.2=1 → 0<D.f x.val) ∧
      ∀ z : PageBoundary.perimeter g, ∃ t : unitInterval, D.f (fiber z t).val=0 := by
  obtain ⟨f,hf,hr,_,close,zeros,lo,hi,hits⟩ := separator g hε thin
  let D : Data g := ⟨f,hf,hr⟩
  let z := (BoundaryCircles.equivalence g hg).symm (0,0)
  obtain ⟨t,ht⟩ := hits z
  let : Nonempty D.Curve := ⟨⟨(fiber z t).val,Prod.ext (fiber z t).property ht⟩⟩
  let W := {x : surface g | |markedHeight g x|<ε}
  have oW : IsOpen W := isOpen_lt (markedHeight g).continuous.abs continuous_const
  have contain (p : D.Curve) : toSurface D p∈W := (zeros (toSurface D p) (show f (toSurface D p).val=0 from congrArg Prod.snd p.property)).1
  obtain ⟨r,A,hR,full,small,core,height⟩ := bicollar_within D W oW contain
  obtain ⟨δ,hδ,band⟩ := small_band D A.target A.open_target fun p => core p ▸ A.map_source (full ▸ mem_univ _)
  refine ⟨D,r,δ,A,hR,hδ,inferInstance,full,core,height,?_,band,close,lo,hi,hits⟩
  intro x hx
  have near : |markedHeight g x|<ε := small hx
  refine ⟨near,(PageBoundary.surfaceEquiv g x).property.resolve_left ?_⟩
  change |(((PageBoundary.surfaceEquiv g x).val.2):ℝ)-1/2|<ε at near
  rintro (h|h)
  · rw [h] at near
    norm_num at near
    linarith
  · rw [h] at near
    norm_num at near
    linarith

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.small_band
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.marked_bicollar
