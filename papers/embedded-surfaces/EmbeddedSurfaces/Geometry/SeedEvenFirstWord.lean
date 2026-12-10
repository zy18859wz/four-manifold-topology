import EmbeddedSurfaces.Geometry.SeedEvenVertical
import EmbeddedSurfaces.Geometry.SeedSeamLongitudes

/-! The first even two-page word and its actual exterior image. Both
page letters are based by the paired ports; the lower page access is the
original southern vertical fiber in the parameter surface. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenFirstWord
open ProductMarking PageBoundary PageCover Horizontal Amalgam Rim Rim.NormalUpdate Rim.RoofStep RimIncidence EvenVertical
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable {g : ℕ} (r : ℕ) (hr : 0<r)
local notation "n₀" => 2*r
local notation "pt" => Horizontal.upper n₀ (south n₀)
local notation "C₀" => (peripheral (evenRegions r hr) ()).range

def pageLetter (i : Fin g) (b : Bool) : Loops (Page g) (south g) :=
  HorizontalBank.castGroup (HorizontalBank.rootSouth g) (PolygonTransport.generatorAt i b ⟨1/2,by constructor <;> norm_num⟩)

def mixed (x y : Loops (Page g) (south g)) : Loops (surface g) (Horizontal.upper g (south g)) :=
  onLoops (Horizontal.upper g) (south g) x * mapBasedLoops (Horizontal.lower g) (.mk (Horizontal.lambda g)) y

/-- The second bank switch is traversed backwards. This is the basis in
which the increasing boundary circuit reads the product of commutators. -/
def candidate : Loops (surface n₀) pt :=
  mixed (pageLetter (⟨0,by omega⟩ : Fin n₀) false) (pageLetter (⟨1,by omega⟩ : Fin n₀) true)

theorem bank_value (i : Fin g) (b : Bool) :
    pageLetter i b = if b then (HorizontalBank.castGroup (HorizontalBank.rootSouth g) (PolygonTransport.generator i))⁻¹
      else HorizontalBank.castGroup (HorizontalBank.rootSouth g) (PolygonTransport.generator i) := by
  cases b <;> simp [pageLetter,PolygonTransport.generator_signed]

theorem in_double (x y : Loops (Page n₀) (south n₀)) :
    basedDouble r hr (mixed x y)=left (C₀).subtype (C₀).subtype x * right (C₀).subtype (C₀).subtype y := by
  apply (basedDouble r hr).symm.injective
  rw [MulEquiv.symm_apply_apply,map_mul,base_upper,base_lower]; rfl

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r) → LongArc)
variable (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4))
variable (c : Coordinates (preliminarySurface r p L arcs o v)) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube (preliminarySurface r p L arcs o v).parametrization) (T : FramedTube s) (h : Aligned c s D)
variable (θ : Circle) (a : Path (Horizontal.upper (2*r) (south (2*r))) (entry c s θ)) (hu : ∀ x, Horizontal.upper (2*r) x ∈ access c s)
variable (hv : ∀ x, Horizontal.lower (2*r) x ∈ access c s) (b : Path (exitPoint c s θ) (Horizontal.lower (2*r) (south (2*r))))
variable (ha : ∀ t, a t∈access c s) (hb : ∀ t, b t∈access c s) (across : (Horizontal.lambda (2*r)).Homotopic (route c s θ a b))
local notation "A" => updated r hr p L arcs o v c s D T h θ a hu
local notation "B" => former r p L arcs o v c s D h θ a
local notation "m" => Cutoff.oldEdge c s
local notation "n" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "ell" => right m n (BasedDiskGroup.toCenter s (T.constantLongitude 1),1)
include hv ha hb across in
/-- Literal alternating product in the rim amalgam for the actual
normal push, including its signed product-vertex longitude. -/
theorem mixed_image (x y : Loops (Page n₀) (south n₀)) :
    A (basedDouble r hr (mixed x y)) =
      left m n (B (onLoops (Horizontal.upper n₀) (south n₀) x)) * ell *
        left m n (B (mapBasedLoops (Horizontal.lower n₀) (.mk (Horizontal.lambda n₀)) y)) * ell⁻¹ := by
  rw [in_double r hr x y,map_mul,(both_vertices r hr p L arcs o v c s D T h θ a hu hv b ha hb across x).1,
    (both_vertices r hr p L arcs o v c s D T h θ a hu hv b ha hb across y).2,MulAut.conj_apply]
  simp only [mul_assoc,MonoidHom.comp_apply]

end EmbeddedSurfaces.Geometry.Seed.EvenFirstWord
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstWord.bank_value
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstWord.in_double
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstWord.mixed_image
