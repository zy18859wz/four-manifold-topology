import EmbeddedSurfaces.Algebra.RangeDouble
import EmbeddedSurfaces.Geometry.SeedPagePresentation
import EmbeddedSurfaces.Geometry.SeedPerimeterComponents

/-! For a positive even index, the polynomial surface group is the double of
the physical page group along its geometric perimeter. -/
noncomputable section
open Set Topology Function OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking Amalgam
variable (r : ℕ) (hr : 0<r)

include hr in
private theorem even_conn : IsPathConnected (perimeter (2*r)) := by
  apply isPathConnected_iff_pathConnectedSpace.mpr
  exact (PerimeterComponents.even_surjective r hr).pathConnectedSpace
    (PerimeterComponents.main _ (by omega)).continuous

def evenRegions : Regions (2*r) Unit where
  patch _ := univ
  isOpen _ := isOpen_univ
  connected _ := by simpa only [inter_univ] using even_conn r hr
  point _ := by
    let d := regions (2*r) (by omega)
    exact ⟨(d.point d.preferred).val,(d.point d.preferred).property.1,mem_univ _⟩
  covers _ _ := ⟨(),mem_univ _⟩
  disjoint h := False.elim (h (Subsingleton.elim _ _))
  preferred := ()

@[simp] theorem even_preferred_point :
    ((evenRegions r hr).point (evenRegions r hr).preferred).val=south (2*r) :=
  component_preferred_point (2*r) (by omega)

local notation "D" => evenRegions r hr
local notation "P" => cover D
local notation "edge" => peripheral D ()

/-- The geometric surface group and the binary pushout of its two marked page groups. -/
def evenDouble : Loops (surface (2*r)) ((surfaceEquiv _).symm (P).basepoint) ≃*
    GroupPushout edge edge := (groupEquiv D).trans (TwoOpen.presentation P edge edge
      (vertex true) (vertex false) (MulEquiv.refl _) (fun x => (attaching_maps D () x).1)
      (fun x => (attaching_maps D () x).2))

theorem even_upper (x : (P).CenterGroup) :
    evenDouble r hr ((groupEquiv D).symm ((P).fromU x)) = left edge edge (vertex true x) := by
  unfold evenDouble
  rw [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  exact TwoOpen.presentation_fromU P edge edge (vertex true) (vertex false) (MulEquiv.refl _) _ _ x

theorem even_lower (x : (P).SideGroup ()) :
    evenDouble r hr ((groupEquiv D).symm ((P).fromV () x)) = right edge edge (vertex false x) := by
  unfold evenDouble
  rw [MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  exact TwoOpen.presentation_fromV P edge edge (vertex true) (vertex false) (MulEquiv.refl _) _ _ x

/-- The actual surface group is the double over the *subgroup* represented by
the geometric perimeter, with no injectivity hypothesis on its inclusion. -/
def evenRangeDouble : Loops (surface (2*r)) ((surfaceEquiv _).symm (P).basepoint) ≃*
    DoubleEmbedding.Double (edge).range :=
  (evenDouble r hr).trans (DoubleEmbedding.rangeDouble edge)

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.evenDouble
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.even_upper
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.even_lower

#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.evenRangeDouble
