import EmbeddedSurfaces.Geometry.RimVerticalMeridianChoice
import EmbeddedSurfaces.Geometry.RimBridgingCycle
import EmbeddedSurfaces.Geometry.RimDiskRoofStep

/-! The two seam replacements in traversal order. Both intermediate and
terminal tubes are obtained from the geometric collars; the second old
factor incorporates the actual intermediate point track. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open FramedTube RimIncidence RoofStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)

/-- A tube for the replacement and a comparison with its crossing parallel.
The choice preserves two-sided smoothness whenever the incoming tube is smooth. -/
private theorem choose_next :
    ∃ K : ProductTube (c.replaceMap k),
      Nonempty ((sectionMap c s D T h).Homotopy (K.unitSection (ContinuousMap.const _ 1))) ∧
      VerticalMeridian.orientedFiber c s K ∧
      ((ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target) →
       ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ K.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ K.chart.symm K.chart.target) := by
  by_cases regular : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target
  · obtain ⟨K,fwd,inv,positive,H⟩ := VerticalMeridian.smooth_next_oriented c s D T h regular.1 regular.2
    exact ⟨K,H,positive,fun _ => ⟨fwd,inv⟩⟩
  · obtain ⟨u,H⟩ := normal c s D T h
    exact ⟨(productTube c s D T h).reframe u,by rwa [ProductTube.reframe_section],
      VerticalMeridian.reframe_productTube_oriented c s D T h u,fun w => (regular w).elim⟩

def nextTube : ProductTube (c.replaceMap k) := (choose_next c s D T h).choose

/-- The positive meridian of the first knot is represented by the oriented
fiber of this very tube at the positive straight end of the annulus. -/
theorem nextTube_oriented : VerticalMeridian.orientedFiber c s (nextTube c s D T h) :=
  (choose_next c s D T h).choose_spec.2.1

def nextHomotopy : (sectionMap c s D T h).Homotopy
    ((nextTube c s D T h).unitSection (ContinuousMap.const _ 1)) :=
  (choose_next c s D T h).choose_spec.1.some

theorem nextTube_smooth
    (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
    (inv : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ (nextTube c s D T h).chart ∧
    ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ (nextTube c s D T h).chart.symm (nextTube c s D T h).chart.target :=
  (choose_next c s D T h).choose_spec.2.2 ⟨fwd,inv⟩

def nextTrack {q : F.surface.carrier} (hq : q ∈ access c s) :=
  (switchPath c s D T h hq).trans ((nextHomotopy c s D T h).evalAt q)

theorem next_basing {q : F.surface.carrier} (hq : q ∈ access c s) (w : Loops _ q) :
    rebase (nextTrack c s D T h hq)
      (onLoops ((nextTube c s D T h).unitSection (ContinuousMap.const _ 1)) q w) =
    mapBasedLoops (sectionMap c s D T h) (.mk (switchPath c s D T h hq)) w := by
  let f := sectionMap c s D T h
  let g := (nextTube c s D T h).unitSection (ContinuousMap.const _ 1)
  let a : Arrow _ _ := .mk (switchPath c s D T h hq)
  let H := nextHomotopy c s D T h
  have eqn := Based.homotopy H q (a ▷ .mk (H.evalAt q)) w
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl] at eqn
  rw [eqn]
  apply toPathClass_injective
  simp only [nextTrack,rebase,toPathClass_mapBasedLoops]
  rfl

variable (c₂ : Coordinates (c.replacement k)) {k₂ : LongArc} (s₂ : Cutoff k₂)
  (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h))
variable {q r : F.surface.carrier} (θ₁ θ₂ : Circle)
  (a₁ : Path q (entry c s θ₁)) (b₁ : Path (exitPoint c s θ₁) r)
  (a₂ : Path q (entry (F:=c.replacement k) c₂ s₂ θ₂)) (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ θ₂) r)
variable (hq₁ : q ∈ access c s) (hr₁ : r ∈ access c s)
    (hq₂ : q ∈ access (F:=c.replacement k) c₂ s₂) (hr₂ : r ∈ access (F:=c.replacement k) c₂ s₂)
    (ha₁ : ∀ t, a₁ t ∈ access c s) (hb₁ : ∀ t, b₁ t ∈ access c s)
    (ha₂ : ∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) (hb₂ : ∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂)
    (miss₁ : ∀ t, (route (F:=c.replacement k) c₂ s₂ θ₂ a₂ b₂) t ∈ access c s) (miss₂ : ∀ t, (route c s θ₁ a₁ b₁) t ∈ access (F:=c.replacement k) c₂ s₂)

include hr₁ hr₂ ha₁ hb₁ ha₂ hb₂ miss₁ miss₂ in
/-- For the actual double replacement, and two geometric one-crossing routes,
the initially null second-route/first-return circuit acquires L₂·L₁⁻¹. The
first longitude is carried through the common outside of the second surgery. -/
theorem two_vertical_letter :
    let w := toLoop ((.mk (route (F:=c.replacement k) c₂ s₂ θ₂ a₂ b₂) : Arrow q r) ▷ (.mk (route c s θ₁ a₁ b₁) : Arrow q r).symm)
    let old := onLoops (D.unitSection (ContinuousMap.const _ 1)) q
    let e₁ := rebase (nextTrack c s D T h hq₁)
    let j₂ := oldFactor c₂ s₂ (oldOutside c₂ s₂ (nextTube c s D T h) h₂ q)
    let L₁ := inserted c s D T h θ₁ a₁
    let L₂ := inserted c₂ s₂ (nextTube c s D T h) T₂ h₂ θ₂ a₂
    let D₂ := nextTube c₂ s₂ (nextTube c s D T h) T₂ h₂
    let ρ := mapBasedLoops (D₂.unitSection (ContinuousMap.const _ 1))
      (.mk (nextTrack c₂ s₂ (nextTube c s D T h) T₂ h₂ hq₂))
    old w = 1 → ρ w = L₂ * (show Loops _ (oldInNew c₂ s₂ (nextTube c s D T h) h₂ q) from j₂ (e₁.symm L₁))⁻¹ := by
  intro w old e₁ j₂ L₁ L₂ D₂ ρ null
  let x := toLoop ((.mk (route c s θ₁ a₁ b₁) : Arrow q r) ▷ (.mk (route (F:=c.replacement k) c₂ s₂ θ₂ a₂ b₂) : Arrow q r).symm)
  have hx : x⁻¹=w := by
    apply toPathClass_injective
    simp [x,w,rev_trans]
  have first := (bridging_cycle c s D T h θ₁ a₁ b₁ (route (F:=c.replacement k) c₂ s₂ θ₂ a₂ b₂) hq₁ hr₁ ha₁ hb₁ miss₁).2
  change mapBasedLoops _ _ x⁻¹ = _ * L₁⁻¹ at first
  rw [hx,show onLoops (D.unitSection (ContinuousMap.const _ 1)) q w=1 from null,map_one,one_mul] at first
  have stored : onLoops (((nextTube c s D T h)).unitSection (ContinuousMap.const _ 1)) q w = e₁.symm (L₁⁻¹) :=
    e₁.apply_eq_iff_eq_symm_apply.mp ((next_basing c s D T h hq₁ w).trans first)
  have second := (bridging_cycle c₂ s₂ (nextTube c s D T h) T₂ h₂ θ₂ a₂ b₂ (route c s θ₁ a₁ b₁) hq₂ hr₂ ha₂ hb₂ miss₂).1
  have finalStep := next_basing c₂ s₂ (nextTube c s D T h) T₂ h₂ hq₂ w
  change ρ w = _ at finalStep
  have inner : j₂ (onLoops ((nextTube c s D T h).unitSection (ContinuousMap.const _ 1)) q w) =
      (j₂ (e₁.symm L₁))⁻¹ :=
    (congrArg j₂ stored).trans ((congrArg j₂ (map_inv e₁.symm L₁)).trans (map_inv j₂ _))
  exact (finalStep.trans second).trans (congrArg (fun t : Loops _
    (oldInNew (F := c.replacement k) c₂ s₂ (nextTube c s D T h) h₂ q) => L₂ * t) inner)
end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.two_vertical_letter

#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.nextTube_smooth

#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.nextTube_oriented
