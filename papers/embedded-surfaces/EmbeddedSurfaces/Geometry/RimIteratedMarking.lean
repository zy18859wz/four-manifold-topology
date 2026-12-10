import EmbeddedSurfaces.Geometry.RimTwoBridges
import EmbeddedSurfaces.Geometry.RimBothFactors

/-! The actual second old-vertex marking through both tubular-section
tracks. It identifies the first knotside and old-side inclusions and
computes the HNN circuit inside the second genuine geometric pushout. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open FramedTube RimIncidence Cutoff RoofStep Amalgam Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
variable {q : F.surface.carrier} (θ : Circle) (a : Path q (entry c s θ))
local notation "ref" => referencePath c s D h θ a
local notation "outside" => c.outside k s.radius
local notation "oldι" => outsideIntoOld c s
local notation "newι" => into outside
local notation "leftEdge" => oldEdge c s
local notation "rightEdge" => RimSurgery.knotEdge (meridian s.normalCircle 1)

def oldMark := rebase ((ref).map (oldι).continuous)
def pushoutMark : Loops (OpenComplement (c.replaceMap k)) (oldInNew c s D h q) ≃* GroupPushout leftEdge rightEdge :=
  (rebase ((ref).map (newι).continuous)).symm.trans (surgeryGroup c s)

variable (hq : q ∈ access c s)
def normalMark := (rebase (nextTrack c s D T h hq)).trans (pushoutMark c s D h θ a)
local notation "D₁" => nextTube c s D T h
local notation "at₁" => normalMark c s D T h θ a hq
local notation "bridge₁" => rebase (nextTrack c s D T h hq)

variable (c₂ : Coordinates (c.replacement k)) {k₂ : LongArc} (s₂ : Cutoff k₂)
variable (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h))
variable (φ : Circle)
variable (a₂ : Path q (entry (F:=c.replacement k) c₂ s₂ φ))

/-- At the second van Kampen torus the old vertex is the entire first
geometric pushout, with both actual intermediate changes of basepoint. -/
def secondVertex : OldGroup c₂ s₂ ≃* GroupPushout leftEdge rightEdge :=
  (oldMark c₂ s₂ D₁ h₂ φ a₂).trans at₁

local notation "V₁" => secondVertex c s D T h θ a hq c₂ s₂ h₂ φ a₂
local notation "old₂" => oldMark c₂ s₂ D₁ h₂ φ a₂
local notation "e₁" => pushoutMark c s D h θ a
local notation "e₂" => pushoutMark c₂ s₂ D₁ h₂ φ a₂
local notation "L₁" => inserted c s D T h θ a
local notation "L₂" => inserted c₂ s₂ D₁ T₂ h₂ φ a₂
local notation "leaf₁" => right leftEdge rightEdge (toCenter s (T.constantLongitude 1),1)
local notation "j₂" => oldFactor c₂ s₂ (oldOutside c₂ s₂ D₁ h₂ q)
local notation "m₂" => oldEdge c₂ s₂
local notation "n₂" => RimSurgery.knotEdge (meridian s₂.normalCircle 1)
local notation "leaf₂" => right m₂ n₂ (toCenter s₂ (T₂.constantLongitude 1),1)

/-- The actual second old vertex sends the transported entire first knot
slice to its canonical first-stage vertex, on the nose. -/
theorem second_knot (z : Loops _ (endCircle s 1)) :
    V₁ ((old₂).symm ((bridge₁).symm (mapBasedLoops (slice c θ) (.mk (exitWhisker c s D h θ a)) z))) =
      right leftEdge rightEdge (toCenter s z,1) := by
  change e₁ (bridge₁ (old₂ ((old₂).symm ((bridge₁).symm _)))) = _
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact (common_presentation c s D h θ a).2 z

theorem second_old (w) :
    V₁ ((old₂).symm ((bridge₁).symm (oldFactor c s (oldOutside c s D h q) w))) =
      left leftEdge rightEdge ((oldMark c s D h θ a).symm w) := by
  change e₁ (bridge₁ (old₂ ((old₂).symm ((bridge₁).symm _)))) = _
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact (common_presentation c s D h θ a).1 w

variable {r : F.surface.carrier} (b : Path (exitPoint c s θ) r)
variable (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ φ) r)
variable (hr : r ∈ access c s)
variable (hq₂ : q ∈ access (F:=c.replacement k) c₂ s₂) (hr₂ : r ∈ access (F:=c.replacement k) c₂ s₂)
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
variable (ha₂ : ∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) (hb₂ : ∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂)
variable (miss₁ : ∀ t, (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) t ∈ access c s)
variable (miss₂ : ∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂)
local notation "w₀" => toLoop ((.mk (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) : Arrow q r) ▷ (.mk (route c s θ a b) : Arrow q r).symm)
local notation "D₂" => nextTube c₂ s₂ D₁ T₂ h₂
local notation "at₂" => normalMark c₂ s₂ D₁ T₂ h₂ φ a₂ hq₂

include hr hr₂ ha hb ha₂ hb₂ miss₁ miss₂ in
/-- The actual terminal push of the HNN circuit in the marked second
pushout, including the structural inclusion of the *first* longitude. -/
theorem marked_letter (null : onLoops (D.unitSection (ContinuousMap.const _ 1)) q w₀=1) :
    at₂ (onLoops ((D₂).unitSection (ContinuousMap.const _ 1)) q w₀) =
      leaf₂ * (left m₂ n₂ ((V₁).symm leaf₁))⁻¹ := by
  have p := two_vertical_letter c s D T h c₂ s₂ T₂ h₂ θ φ a b a₂ b₂ hq hr hq₂ hr₂ ha hb ha₂ hb₂ miss₁ miss₂ null
  have first := second_knot c s D T h θ a hq c₂ s₂ h₂ φ a₂ (T.constantLongitude 1)
  have invEq : (old₂).symm ((bridge₁).symm L₁) = (V₁).symm leaf₁ := (V₁).apply_eq_iff_eq_symm_apply.mp first
  refine (congrArg e₂ p).trans ?_
  have hL : e₂ L₂=leaf₂ := (common_presentation c₂ s₂ D₁ h₂ φ a₂).2 _
  have hO : e₂ (j₂ ((bridge₁).symm L₁)) = left m₂ n₂ ((V₁).symm leaf₁) :=
    ((common_presentation c₂ s₂ D₁ h₂ φ a₂).1 _).trans (congrArg (left m₂ n₂) invEq)
  rw [map_mul,map_inv,hL]
  exact congrArg (fun t => leaf₂ * t⁻¹) hO

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.second_knot
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.second_old
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.marked_letter
