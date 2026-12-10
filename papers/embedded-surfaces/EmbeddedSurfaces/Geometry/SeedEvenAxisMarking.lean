import EmbeddedSurfaces.Geometry.SeedEvenFirstPrimitive
import EmbeddedSurfaces.Geometry.SeedEvenFirstImage
import EmbeddedSurfaces.Geometry.SeedEvenPeripheral
import EmbeddedSurfaces.Algebra.TorusCoordinates

/-! Signed even banks in the genuine old vertex outside the physical torus subgroup. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenAxisMarking
open ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff RimIncidence EvenVertical
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ)
local notation "g₀" => 2*r
local notation "x₀" => south g₀
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "q₀" => up x₀
local notation "λ₀" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)

variable (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r) → LongArc)
variable (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4))
variable (c : Coordinates (preliminarySurface r p A arcs o v)) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube (preliminarySurface r p A arcs o v).parametrization)
variable (T : FramedTube s) (h : Aligned c s D)
variable (θ : Circle) (a : Path (Horizontal.upper (2*r) (south (2*r))) (entry c s θ))
variable (b : Path (exitPoint c s θ) (Horizontal.lower (2*r) (south (2*r))))
variable (hu : ∀ y, Horizontal.upper (2*r) y ∈ access c s) (hv : ∀ y, Horizontal.lower (2*r) y ∈ access c s)
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
local notation "s₀" => D.unitSection (ContinuousMap.const _ 1)
local notation "s₁" => (nextTube c s D T h).unitSection (ContinuousMap.const _ 1)
local notation "m" => oldEdge c s
local notation "n" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "ι" => (left m n).comp ((oldMark c s D h θ a).symm.toMonoidHom.comp ((onLoops s₀ q₀).comp (onLoops up x₀)))
local notation "ℓ₁" => right m n (BasedDiskGroup.toCenter s (T.constantLongitude 1),1)
local notation "ρ" => (normalMark c s D T h θ a (hu x₀)).toMonoidHom.comp (onLoops s₁ q₀)


local notation "U" => (oldMark c s D h θ a).symm.toMonoidHom.comp ((onLoops s₀ q₀).comp (onLoops up x₀))
local notation "w" => SeamLongitudes.main (2*r) (by omega)

private theorem abelian_handles {g : ℕ} (z : Fin g → Zc) (count : ℕ) (bound : 2*count≤g) :
    SeamLongitudes.handles z count bound=1 := by
  induction count with
  | zero => rfl
  | succ j ih =>
    rw [SeamLongitudes.handles,ih]
    simp [commutatorElement_def,mul_comm,mul_left_comm]

private theorem bank_out (hr : 0<r) (i : Fin g₀) (b : Bool) (z : ℤ) :
    EvenFirstWord.pageLetter i b≠w^z := by
  let e := EvenFirstPrimitive.pageCoordinate i
  have main := SeamLongitudes.even_eval r hr e _ (fun _ => rfl)
  rw [abelian_handles] at main
  intro he
  have value := congrArg e he
  rw [map_zpow,main,one_zpow] at value
  change EvenFirstPrimitive.pageCoordinate i (EvenFirstWord.pageLetter i b)=1 at value
  rw [EvenFirstPrimitive.bank_value,ite_eq_left rfl] at value
  cases b <;> contradiction

/-- The actual marked torus is embedded and no signed bank from the page
belongs to its image. -/
def EdgeData : Prop :=
    Injective m ∧ ∀ (i : Fin g₀) (b : Bool), U (EvenFirstWord.pageLetter i b)∉(m).range

theorem edges (hr : 0<r) (χ : OldGroup c s →* Zc)
    (mu : χ (oldMeridian c s)=.ofAdd 1) (faithful : Injective U) (null : ∀ z, χ (U z)=1)
    (slope : oldSlope c s=U w) : EdgeData r p A arcs o v c s D h θ a := by
  have zero : χ (oldSlope c s)=1 := slope ▸ null _
  have inj := TorusCoordinates.injective m χ mu zero (fun hf =>
    even_main_infinite r hr (faithful.isOfFinOrder_iff.mp (slope ▸ hf)))
  refine ⟨inj,?_⟩
  rintro i b ⟨⟨u,z⟩,eqn⟩
  have fst : u=1 := (TorusCoordinates.detect m χ mu zero (u,z)).symm.trans ((congrArg χ eqn).trans (null _))
  subst u
  rw [TorusCoordinates.coordinates] at eqn
  change _^(0:ℤ) * oldSlope c s ^ z.toAdd = _ at eqn
  rw [zpow_zero,one_mul,slope] at eqn
  exact bank_out r hr i b z.toAdd (faithful (((U).map_zpow w z.toAdd).trans eqn)).symm

end EmbeddedSurfaces.Geometry.Seed.EvenAxisMarking
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenAxisMarking.edges
