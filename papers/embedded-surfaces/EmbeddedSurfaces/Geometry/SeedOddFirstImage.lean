import EmbeddedSurfaces.Geometry.SeedOddVertical
import EmbeddedSurfaces.Geometry.SeedOddCircuitWord

/-! The first odd circuit in the single based geometric marking of two rim pushouts. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace EmbeddedSurfaces.Geometry.Seed.OddFirstImage
open OddVertical ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff RimIncidence
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ)
local notation "g₀" => 2*r+1
local notation "x₀" => south g₀
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "q₀" => up x₀
local notation "C₀" => (peripheral (oddRegions r) false).range
local notation "W₀" => (peripheral (oddRegions r) true).range
local notation "H" => oddPhysical r (.refl q₀)
local notation "bridge" => oddBridge r (.refl q₀)
local notation "λ₀" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)

variable (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r+1) → LongArc)
variable (o : Orientation 2 (surface (2*r+1))) (v : Orientation 4 (StandardSphere 4))
variable (c : Coordinates (preliminarySurface r p A arcs o v)) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube (preliminarySurface r p A arcs o v).parametrization)
variable (T : FramedTube s) (h : Aligned c s D)
variable (θ : Circle) (a : Path (Horizontal.upper (2*r+1) (south (2*r+1))) (entry c s θ))
variable (b : Path (exitPoint c s θ) (Horizontal.lower (2*r+1) (south (2*r+1))))
variable (hu : ∀ y, Horizontal.upper (2*r+1) y ∈ access c s) (hv : ∀ y, Horizontal.lower (2*r+1) y ∈ access c s)
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
variable (c₂ : Coordinates (c.replacement k)) {k₂ : LongArc} (s₂ : Cutoff k₂)
variable (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h))
variable (φ : Circle) (a₂ : Path (Horizontal.upper (2*r+1) (south (2*r+1))) (entry (F:=c.replacement k) c₂ s₂ φ))
variable (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ φ) (Horizontal.lower (2*r+1) (south (2*r+1))))
variable (hu₂ : ∀ y, Horizontal.upper (2*r+1) y ∈ access (F:=c.replacement k) c₂ s₂)
variable (hv₂ : ∀ y, Horizontal.lower (2*r+1) y ∈ access (F:=c.replacement k) c₂ s₂)
variable (ha₂ : ∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) (hb₂ : ∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂)
variable (miss₁ : ∀ t, (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) t ∈ access c s)
variable (miss₂ : ∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂)
local notation "r₁" => Path.Homotopic.Quotient.mk (route c s θ a b)
local notation "r₂" => Path.Homotopic.Quotient.mk (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂)
local notation "ref" => oldMark c s D h θ a
local notation "V₁" => secondVertex c s D T h θ a (hu x₀) c₂ s₂ h₂ φ a₂
local notation "m" => oldEdge c s
local notation "n" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "m₂" => oldEdge c₂ s₂
local notation "n₂" => RimSurgery.knotEdge (meridian s₂.normalCircle 1)
local notation "D₁" => nextTube c s D T h
local notation "D₂" => nextTube c₂ s₂ D₁ T₂ h₂
local notation "s₀" => D.unitSection (ContinuousMap.const _ 1)
local notation "s₁" => (D₁).unitSection (ContinuousMap.const _ 1)
local notation "sFinal" => (D₂).unitSection (ContinuousMap.const _ 1)
local notation "firstMark" => normalMark c s D T h θ a (hu x₀)
local notation "lastMark" => normalMark c₂ s₂ D₁ T₂ h₂ φ a₂ (hu₂ x₀)
local notation "ρ₀" => (ref).symm.toMonoidHom.comp (onLoops s₀ q₀)
local notation "f" => (ρ₀).comp (onLoops up x₀)
local notation "old" => (left m₂ n₂).comp (V₁).symm.toMonoidHom
local notation "ρ" => (lastMark).toMonoidHom.comp (onLoops sFinal q₀)
local notation "l₁" => BasedDiskGroup.toCenter s (T.constantLongitude 1)
local notation "l₂" => BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1)


local notation "F₀" => (old).comp ((left m n).comp f)
local notation "L₁" => old (right m n (l₁,1))
local notation "L₂" => right m₂ n₂ (l₂,1)
local notation "d₀" => OddPeripheralMarks.correctionLoop r
local notation "τ₀" => toLoop (.mk (OddProductDisk.circuit r))

/-- Three restrictions of one based, marked push-off. The final line identifies
the β₂-based longitude as the second vertex longitude rewhiskered by the
actual upper-page push of the access difference. -/
def CommonMarking : Prop :=
    (∀ z, ρ (onLoops up x₀ z)=F₀ z) ∧
    (∀ z, ρ (mapBasedLoops lo λ₀ z)=MulAut.conj L₁ (F₀ z)) ∧
    ρ bridge=L₂ * L₁⁻¹ ∧
    ρ τ₀=MulAut.conj (F₀ d₀)⁻¹ L₂ * L₁⁻¹

include ha hb ha₂ hb₂ miss₁ miss₂ hv hv₂ in
theorem marked (preferred : λ₀=r₁) (between : bridge=toLoop (r₂ ▷ (r₁).symm))
    (null : onLoops s₀ q₀ bridge=1)
    (initial : ∀ z, onLoops s₀ q₀ (mapBasedLoops lo λ₀ z)=onLoops s₀ q₀ (onLoops up x₀ z)) :
    CommonMarking r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂ := by
  have top (z) : ρ (onLoops up x₀ z)=F₀ z :=
    (terminal_pages c s D T h up lo x₀ θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ hu₂ hv₂ miss₂ z).1
  have bot (z) : ρ (mapBasedLoops lo λ₀ z)=MulAut.conj L₁ (F₀ z) := by
    have e := (terminal_pages c s D T h up lo x₀ θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ hu₂ hv₂ miss₂ z).2
    rw [←preferred] at e
    exact e.trans (congrArg (fun y => MulAut.conj L₁ (old (left m n ((ref).symm y)))) (initial z))
  have letter : ρ bridge=L₂*L₁⁻¹ := by
    rw [between] at null ⊢
    exact marked_letter c s D T h θ a (hu x₀) c₂ s₂ T₂ h₂ φ a₂ b b₂ (hv x₀) (hu₂ x₀) (hv₂ x₀)
      ha hb ha₂ hb₂ miss₁ miss₂ null
  refine ⟨top,bot,letter,?_⟩
  have e := congrArg (ρ) (OddCircuitWord.based_word r)
  rw [Based.based_refl,map_mul,map_mul,map_inv,letter,top,bot,MulAut.conj_apply] at e
  simp only [MulAut.conj_apply,inv_inv]
  calc
    ρ τ₀ = (F₀ d₀)⁻¹ * (F₀ d₀ * ρ τ₀ * (L₁ * F₀ d₀ * L₁⁻¹)⁻¹) * (L₁ * F₀ d₀ * L₁⁻¹) := by group
    _ = _ := by rw [←e]; group

end EmbeddedSurfaces.Geometry.Seed.OddFirstImage
#print axioms EmbeddedSurfaces.Geometry.Seed.OddFirstImage.marked
