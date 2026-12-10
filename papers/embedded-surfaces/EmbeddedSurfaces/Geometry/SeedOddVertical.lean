import EmbeddedSurfaces.Algebra.ConjugatedOdd
import EmbeddedSurfaces.Geometry.RimIteratedPages
import EmbeddedSurfaces.Geometry.RimSourceSlope
import EmbeddedSurfaces.Geometry.SeedParityPresentation

/-! Two signed transverse rim replacements on the actual odd preliminary surface.
The HNN vertices and stable circuit are evaluated in one geometric complement.
Both slope assumptions are equalities of based loops in the parameter surface. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace EmbeddedSurfaces.Geometry.Seed.OddVertical
open ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff RimIncidence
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

private theorem upper_eq (z : Loops (Page g₀) x₀) :
    (H).symm (OddDouble.upper C₀ W₀ z)=onLoops up x₀ z := by
  apply (H).injective
  rw [MulEquiv.apply_symm_apply,←Based.based_refl,odd_physical_upper]
private theorem lower_eq (z : Loops (Page g₀) x₀) :
    (H).symm (OddDouble.lower C₀ W₀ z)=mapBasedLoops lo λ₀ z := by
  apply (H).injective
  rw [MulEquiv.apply_symm_apply]
  have e := odd_physical_lower r (.refl q₀) z
  rw [Path.Homotopic.Quotient.refl_trans] at e
  exact e.symm
private theorem letter_eq : (H).symm (OddDouble.stableLoop C₀ W₀)=bridge :=
  ((H).symm_apply_eq.mpr (odd_physical_letter r (.refl q₀)).symm)

private theorem powers {U G J : Type*} [Group U] [Group G] [Group J]
    (C : Subgroup U) (γ : Zc ≃* C) (f : U →* J) (L : Zc × Zc →* G)
    (m n : G) (e : G →* J) (edge : ∀ z, L z=m^z.1.toAdd*n^z.2.toAdd)
    (h : e n=f (γ (.ofAdd 1) : U)) (z : Zc) : e (L (1,z))=f (γ z : U) := by
  rw [edge]
  change e (m^(0:ℤ)*n^z.toAdd)=_
  rw [zpow_zero,one_mul,map_zpow,h,←map_zpow]
  exact congrArg f (congrArg Subtype.val (MonoidHom.apply_mint _ γ.toMonoidHom z).symm)

private theorem detected {G : Type*} [Group G] (L : Zc × Zc →* G) (m n : G)
    (χ : G →* Zc) (edge : ∀ z, L z=m^z.1.toAdd*n^z.2.toAdd)
    (hm : χ m=.ofAdd 1) (hn : χ n=1) (z : Zc × Zc) : χ (L z)=z.1 := by
  rw [edge,map_mul,map_zpow,map_zpow,hm,hn,one_zpow,mul_one]
  exact (MonoidHom.apply_mint Zc (MonoidHom.id _) z.1).symm

variable (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r+1) → LongArc)
variable (o : Orientation 2 (surface (2*r+1))) (v : Orientation 4 (StandardSphere 4))
abbrev preliminarySurface := DiskHistory.oriented p A arcs o v (List.finRange g₀) (List.nodup_finRange g₀)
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

variable (χ : OldGroup c s →* Zc)
variable (K : Alexander.Marking (Loops _ (s.normalCircle 1)))
variable (K₂ : Alexander.Marking (Loops _ (s₂.normalCircle 1)))
variable (γ : Zc ≃* (peripheral (oddRegions r) false).range) (η : Zc ≃* (peripheral (oddRegions r) true).range)

include ha hb ha₂ hb₂ miss₁ miss₂ hv hu₂ hv₂ in
theorem normal_injective
    (preferred : λ₀=r₁) (circuit : bridge=toLoop (r₂ ▷ (r₁).symm))
    (initialBridge : onLoops s₀ q₀ bridge=1)
    (same : ∀ z, ρ₀ (mapBasedLoops lo λ₀ z)=f z) (faithful : Injective f) (null : ∀ z, χ (f z)=1)
    (core : sourceSlope c s θ a=onLoops up x₀ (γ (.ofAdd 1) : Loops (Page g₀) x₀))
    (core₂ : sourceSlope c₂ s₂ φ a₂=onLoops up x₀ (η (.ofAdd 1) : Loops (Page g₀) x₀))
    (mu : χ (oldMeridian c s)=.ofAdd 1)
    (kp : K.meridian = meridian s.normalCircle 1) (kp₂ : K₂.meridian = meridian s₂.normalCircle 1)
    (kz : K.character l₁=1) (ki : orderOf l₁=0) (kz₂ : K₂.character l₂=1) (ki₂ : orderOf l₂=0)
    (mu₂ : ∀ ψ : GroupPushout m n →* Zc, (∀ x, ψ (left m n x)=χ x) →
      (∀ x, ψ (right m n x)=K.character x.1) → ψ (V₁ (oldMeridian c₂ s₂))=.ofAdd 1) :
    Injective (onLoops sFinal q₀) := by
  let M : Alexander.Marking _ := ⟨K.character,meridian s.normalCircle 1,kp ▸ K.positive⟩
  let M₂ : Alexander.Marking _ := ⟨K₂.character,meridian s₂.normalCircle 1,kp₂ ▸ K₂.positive⟩
  have slope : oldSlope c s=f (γ (.ofAdd 1) : Loops (Page g₀) x₀) := by
    apply (ref).eq_symm_apply.mpr
    exact (pushes_slope c s D h θ a).trans (congrArg (onLoops s₀ q₀) core)
  have det := detected m _ _ χ (old_edge_powers c s) mu ((congrArg χ slope).trans (null _))
  let χ₁ := ConjugatedOdd.firstCharacter m M χ det
  have slope₂ : V₁ (oldSlope c₂ s₂)=left m n (f (η (.ofAdd 1) : Loops (Page g₀) x₀)) := by
    have e := pushes_slope c₂ s₂ D₁ h₂ φ a₂
    change (oldMark c₂ s₂ D₁ h₂ φ a₂) (oldSlope c₂ s₂)=_ at e
    change firstMark ((oldMark c₂ s₂ D₁ h₂ φ a₂) (oldSlope c₂ s₂))=_
    rw [e,core₂]
    exact (marked_pages c s D T h up lo x₀ θ a b hu hv ha hb _).1
  have null₂ : χ₁ (V₁ (oldSlope c₂ s₂))=1 := by
    rw [slope₂]
    exact (lift_left ..).trans (null _)
  have det₂ := detected m₂ _ _ (χ₁.comp (V₁).toMonoidHom) (old_edge_powers c₂ s₂)
    (mu₂ χ₁ (fun _ => lift_left ..) (fun _ => lift_right ..)) null₂
  let Z := (ρ).comp (H).symm.toMonoidHom
  have inc : Injective Z := by
    apply ConjugatedOdd.injective m M f C₀ W₀ γ η l₁ V₁ m₂ M₂ l₂ χ det
      (powers C₀ γ f m _ _ (MonoidHom.id _) (old_edge_powers c s) slope) null faithful kz ki det₂
      (powers W₀ η ((left m n).comp f) m₂ _ _ (V₁).toMonoidHom (old_edge_powers c₂ s₂) slope₂) kz₂ ki₂
    · intro z
      change ρ ((H).symm _) = _
      rw [upper_eq]
      exact (terminal_pages c s D T h up lo x₀ θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ hu₂ hv₂ miss₂ z).1
    · intro z
      change ρ ((H).symm _) = _
      rw [lower_eq,preferred]
      have e := (terminal_pages c s D T h up lo x₀ θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ hu₂ hv₂ miss₂ z).2
      have d := same z
      rw [preferred] at d
      exact e.trans (congrArg (fun y => MulAut.conj (old (right m n (l₁,1))) (old (left m n y))) d)
    · change ρ ((H).symm _) = _
      rw [letter_eq,circuit]
      rw [circuit] at initialBridge
      exact marked_letter c s D T h θ a (hu x₀) c₂ s₂ T₂ h₂ φ a₂ b b₂ (hv x₀) (hu₂ x₀) (hv₂ x₀)
        ha hb ha₂ hb₂ miss₁ miss₂ initialBridge
  intro x y eqn
  apply (H).injective
  apply inc
  change lastMark (onLoops sFinal q₀ ((H).symm (H x)))=lastMark (onLoops sFinal q₀ ((H).symm (H y)))
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,eqn]
end EmbeddedSurfaces.Geometry.Seed.OddVertical
#print axioms EmbeddedSurfaces.Geometry.Seed.OddVertical.normal_injective
