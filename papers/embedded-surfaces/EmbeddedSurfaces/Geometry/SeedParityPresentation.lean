import EmbeddedSurfaces.Geometry.SeedPageVertexMaps

/-! The geometric even and odd surface group presentations at any common
approach to the upper south point. This is the basing of the actual
horizontal push-off computations. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking Amalgam
section Even
variable (r : ℕ) (hr : 0<r) {q : surface (2*r)}
local notation "D" => evenRegions r hr
local notation "P" => cover D
local notation "C" => (peripheral D ()).range
variable (a : Arrow q (Horizontal.upper (2*r) (south (2*r))))

def evenPhysical : Loops (surface (2*r)) q ≃* DoubleEmbedding.Double C :=
  (physical D a).symm.trans ((groupEquiv D).symm.trans (evenRangeDouble r hr))

theorem even_physical_upper (w : Loops _ (south (2*r))) :
    evenPhysical r hr a (mapBasedLoops (Horizontal.upper _) a w)=left (C).subtype (C).subtype w := by
  rw [←physical_upper D a]
  simp only [evenPhysical,evenRangeDouble,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,
    even_upper,MulEquiv.apply_symm_apply,DoubleEmbedding.rangeDouble_left]

theorem even_physical_lower (w : Loops _ (south (2*r))) :
    evenPhysical r hr a (mapBasedLoops (Horizontal.lower _) (a ▷ .mk (Horizontal.lambda _)) w) =
      right (C).subtype (C).subtype w := by
  rw [←physical_lower D a (even_preferred_point r hr)]
  simp only [evenPhysical,evenRangeDouble,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,
    even_lower,MulEquiv.apply_symm_apply,DoubleEmbedding.rangeDouble_right]
end Even

section Odd
variable (r : ℕ) {q : surface (2*r+1)}
local notation "D" => oddRegions r
local notation "P" => cover D
local notation "C₁" => (peripheral D false).range
local notation "C₂" => (peripheral D true).range
variable (a : Arrow q (Horizontal.upper (2*r+1) (south (2*r+1))))
def oddPhysical : Loops (surface (2*r+1)) q ≃* OddDouble.Surface C₁ C₂ :=
  (physical D a).symm.trans ((groupEquiv D).symm.trans (oddHNN r))

theorem odd_physical_upper (w : Loops _ (south (2*r+1))) :
    oddPhysical r a (mapBasedLoops (Horizontal.upper _) a w)=OddDouble.upper C₁ C₂ w := by
  rw [←physical_upper D a]
  simp only [oddPhysical,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,odd_upper,MulEquiv.apply_symm_apply]

theorem odd_physical_lower (w : Loops _ (south (2*r+1))) :
    oddPhysical r a (mapBasedLoops (Horizontal.lower _) (a ▷ .mk (Horizontal.lambda _)) w) =
      OddDouble.lower C₁ C₂ w := by
  rw [←physical_lower D a (circle_preferred_point _)]
  simp only [oddPhysical,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,odd_lower,MulEquiv.apply_symm_apply]

/-- The stable loop at the chosen physical basepoint runs through the
second boundary and returns along the preferred south vertical. -/
def oddBridge : Loops (surface (2*r+1)) q := physical D a ((P).stableLetter () true)

theorem odd_physical_letter : oddPhysical r a (oddBridge r a)=OddDouble.stableLoop C₁ C₂ := by
  simp only [oddPhysical,oddBridge,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,odd_letter]
end Odd

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.even_physical_upper
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.even_physical_lower
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_physical_upper
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_physical_lower
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_physical_letter
