import EmbeddedSurfaces.Geometry.SeedOddFirstImage
import EmbeddedSurfaces.Algebra.PushoutWhisker
import EmbeddedSurfaces.Geometry.RimVerticalMeridian

/-! Canonical β₂-based outer rim decomposition of the geometric odd exterior. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace EmbeddedSurfaces.Geometry.Seed.OddBetaAmbient
open OddFirstImage OddVertical ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff RimIncidence
attribute [local irreducible] ProductMarking.actual
private theorem tube_commutes {S E : Type} [TopologicalSpace S] [TopologicalSpace E]
    (j : C(S × Circle,E)) (p : S) (z : Loops S p) : Commute (Boundary.sectionHom j p z) (Boundary.meridian j p) := by
  let sec := (ContinuousMap.id S).prodMk (ContinuousMap.const S (1:Circle))
  let fib := Boundary.fiber p
  let v := (winding (1:Circle)).symm (.ofAdd 1)
  have top : product p (1:Circle) (onLoops sec p z)=(z,1) := by
    obtain ⟨⟨x⟩⟩ := z
    induction x using Path.Homotopic.Quotient.ind with | mk x => rfl
  have mer (u : Loops Circle 1) : product p (1:Circle) (onLoops fib 1 u)=(1,u) := by
    obtain ⟨⟨x⟩⟩ := u
    induction x using Path.Homotopic.Quotient.ind with | mk x => rfl
  have comm : Commute (onLoops sec p z) (onLoops fib 1 v) := by
    apply (commute_map_iff (product p (1:Circle)).injective).mp
    rw [top,mer]
    exact Prod.commute_iff.mpr ⟨Commute.one_right _,Commute.one_left _⟩
  change Commute (onLoops (j.comp sec) p z) (onLoops (j.comp fib) 1 v)
  rw [onLoops_comp,onLoops_comp]
  exact comm.map (onLoops j (p,1))
private theorem map_word {G H : Type*} [Group G] [Group H] (J : G →* H)
    (t x y c : G) (x' y' c' : H) (e : t=MulAut.conj c⁻¹ y*x⁻¹)
    (hc : J c=c') (hx : J x=x') (hy : J y=MulAut.conj c' y') : J t=y'*x'⁻¹ := by
  rw [e]
  change J (c⁻¹*y*(c⁻¹)⁻¹*x⁻¹)=_
  simp only [map_mul,map_inv,inv_inv,hc,hx,hy]
  change c'⁻¹*(c'*y'*c'⁻¹)*c'*x'⁻¹=_
  group

private theorem map_conjugate {G H : Type*} [Group G] [Group H] (J : G →* H) (x y : G) (x' y' : H)
    (h : J x=x') (k : J y=y') : J (MulAut.conj x y)=MulAut.conj x' y' := by
  simp only [MulAut.conj_apply,map_mul,map_inv,h,k]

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


local notation "c₀" => (V₁).symm (left m n (f d₀))
local notation "mβ" => whiskeredEdge m₂ c₀
local notation "J" => changeWhisker m₂ n₂ c₀
local notation "leaf₁" => right m n (l₁,1)
local notation "ℓβ₁" => left mβ n₂ ((V₁).symm leaf₁)
local notation "ℓβ₂" => right mβ n₂ (l₂,1)
local notation "fβ" => (left mβ n₂).comp ((V₁).symm.toMonoidHom.comp ((left m n).comp f))

/-- Both knot groups now have their structural vertex maps in this presentation.
In particular the product boundary has exactly the manuscript longitude order. -/
theorem beta_word (stage : CommonMarking r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂) :
    J (ρ τ₀)=ℓβ₂ * ℓβ₁⁻¹ ∧
    (∀ z, J (ρ (onLoops up x₀ z))=fβ z) ∧
    (∀ z, J (ρ (mapBasedLoops lo λ₀ z))=MulAut.conj ℓβ₁ (fβ z)) := by
  obtain ⟨top,bot,_,curve⟩ := stage
  have hx (x) : J (F₀ x)=fβ x := whisker_left m₂ n₂ c₀ _
  have ha₁ : J L₁=ℓβ₁ := whisker_left m₂ n₂ c₀ _
  have ha₂ : J L₂=MulAut.conj (fβ d₀) ℓβ₂ := whisker_right m₂ n₂ c₀ _
  refine ⟨?_,fun z => (congrArg J (top z)).trans (hx z),?_⟩
  · exact map_word (J).toMonoidHom _ _ _ _ _ _ _ curve (hx _) ha₁ ha₂
  · intro z
    exact (congrArg J (bot z)).trans (map_conjugate (J).toMonoidHom _ _ _ _ ha₁ (hx z))

include hv ha hb in
/-- The rewhiskering fixes the *actual* second meridian in its old vertex
and sends the second slope to the upper push of the β₂-based exceptional
boundary. These are both coordinates of the new geometric edge map. -/
theorem beta_edge
    (core₂ : sourceSlope c₂ s₂ φ a₂=onLoops up x₀ (MulAut.conj d₀ (SeamLongitudes.exceptional r))) :
    mβ (.ofAdd 1,1)=oldMeridian c₂ s₂ ∧
    V₁ (mβ (1,.ofAdd 1))=left m n (f (SeamLongitudes.exceptional r)) := by
  let ref₂ := oldMark c₂ s₂ D₁ h₂ φ a₂
  have first (w) : firstMark (onLoops s₁ q₀ (onLoops up x₀ w))=left m n (f w) :=
    (marked_pages c s D T h up lo x₀ θ a b hu hv ha hb w).1
  have corr : ref₂ c₀ = onLoops s₁ q₀ (onLoops up x₀ d₀) := by
    apply (firstMark).injective
    change V₁ ((V₁).symm _) = _
    rw [MulEquiv.apply_symm_apply,first]
  have cent : Commute c₀ (oldMeridian c₂ s₂) := by
    apply (commute_map_iff ref₂.injective).mp
    change Commute (ref₂ c₀) ((oldMark c₂ s₂ D₁ h₂ φ a₂) _)
    rw [corr,VerticalMeridian.oldMark_meridian]
    exact tube_commutes (D₁).boundary q₀ _
  have slope : V₁ (oldSlope c₂ s₂)=left m n (f (MulAut.conj d₀ (SeamLongitudes.exceptional r))) := by
    have e := pushes_slope c₂ s₂ D₁ h₂ φ a₂
    change ref₂ (oldSlope c₂ s₂)=_ at e
    change firstMark (ref₂ _)=_
    rw [e,core₂]
    exact first _
  constructor
  · change c₀⁻¹ * oldEdge c₂ s₂ (.ofAdd 1,1) * (c₀⁻¹)⁻¹=_
    rw [old_edge_powers]
    change c₀⁻¹ * (oldMeridian c₂ s₂ ^ (1:ℤ) * oldSlope c₂ s₂ ^ (0:ℤ)) * (c₀⁻¹)⁻¹=_
    rw [zpow_one,zpow_zero,mul_one,cent.inv_left.eq,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  · change V₁ (c₀⁻¹ * oldEdge c₂ s₂ (1,.ofAdd 1) * (c₀⁻¹)⁻¹)=_
    rw [old_edge_powers]
    change V₁ (c₀⁻¹ * (oldMeridian c₂ s₂ ^ (0:ℤ) * oldSlope c₂ s₂ ^ (1:ℤ)) * (c₀⁻¹)⁻¹)=_
    rw [zpow_zero,zpow_one,one_mul,inv_inv,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,slope,MulAut.conj_apply]
    simp only [map_mul,map_inv]
    group

end EmbeddedSurfaces.Geometry.Seed.OddBetaAmbient
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBetaAmbient.beta_word
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBetaAmbient.beta_edge
