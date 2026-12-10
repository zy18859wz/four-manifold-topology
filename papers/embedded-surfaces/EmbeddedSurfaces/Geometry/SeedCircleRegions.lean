import EmbeddedSurfaces.Geometry.SeedPagePresentation
import EmbeddedSurfaces.Geometry.SeedBoundaryCircles

/-! The open overlaps for the two pages, indexed by the actual boundary
circles and coordinatized by their marked circle and transverse interval. -/
noncomputable section
open Set Topology Function
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking BoundaryCircles
variable {g : ℕ} {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
variable (e : perimeter g ≃ₜ κ × Clock)

private def fiber (j : κ) : Set (perimeter g) := {p | (e p).1=j}
private theorem openFiber (j : κ) : IsOpen (fiber e j) := by
  exact (isOpen_discrete ({j}:Set κ)).preimage (continuous_fst.comp e.continuous)
private def patch (j : κ) := (isOpen_induced_iff.mp (openFiber e j)).choose
private theorem preimage (j : κ) : Subtype.val ⁻¹' (patch e j)=fiber e j :=
  (isOpen_induced_iff.mp (openFiber e j)).choose_spec.2
private theorem inPatch (j : κ) (x : perimeter g) :
    x.val∈patch e j ↔ (e x).1=j := by
  change x∈Subtype.val ⁻¹' (patch e j) ↔ _
  rw [preimage]; rfl

theorem circle_patch {j : κ} (p : perimeter g) (h : (e p).1=j) : p.val∈patch e j :=
  (inPatch e j _).mpr h

def boundaryCoordinate (j : κ) : ↥(perimeter g ∩ patch e j) ≃ₜ Clock where
  toFun x := (e ⟨x.val,x.property.1⟩).2
  invFun z := ⟨(e.symm (j,z)).val,(e.symm (j,z)).property,(inPatch e j _).mpr (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    have h := (inPatch e j ⟨x.val,x.property.1⟩).mp x.property.2
    let a : perimeter g := ⟨x.val,x.property.1⟩
    change (e.symm (j,(e a).2)).val=a.val
    exact congrArg Subtype.val (e.symm_apply_eq.mpr (show (j,(e a).2)=e a from Prod.ext h.symm rfl))
  right_inv z := by simp
  continuous_toFun := by exact continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def circleRegions : Regions g κ where
  patch := patch e
  isOpen j := (isOpen_induced_iff.mp (openFiber e j)).choose_spec.1
  connected j := isPathConnected_iff_pathConnectedSpace.mpr (boundaryCoordinate e j).symm.pathConnectedSpace
  point j := by
    classical
    by_cases h : (e (southPoint g)).1=j
    · exact ⟨(southPoint g).val,(southPoint g).property,(inPatch e j _).mpr h⟩
    · exact (boundaryCoordinate e j).symm 0
  covers x hx := ⟨(e ⟨x,hx⟩).1, (inPatch e _ _).mpr rfl⟩
  disjoint h := by
    apply disjoint_left.mpr
    intro x a b
    exact h (((inPatch e _ ⟨x,a.1⟩).mp a.2).symm.trans ((inPatch e _ ⟨x,a.1⟩).mp b.2))
  preferred := (e (southPoint g)).1

@[simp] theorem circle_preferred_point : ((circleRegions e).point (circleRegions e).preferred).val=south g := by
  simp only [circleRegions,dif_pos rfl]
  rfl

/-- Each overlap of the actual surface consists of one explicit open annulus. -/
def annulus (j : κ) : seam g ((circleRegions e).patch j) ≃ₜ Clock × Middle :=
  (seamEquiv g _).trans ((boundaryCoordinate e j).prodCongr (Homeomorph.refl _))

/-- The south boundary, along which the preferred vertical basing runs, is
indexed by false in the odd case. -/
def oddCoordinates (r : ℕ) : perimeter (2*r+1) ≃ₜ Bool × Clock := by
  let q : CircuitIndex.Color (2*r+1) ≃ Bool := (finCongr (by
    change 1+(2*r+1)%2=2; omega)).trans finTwoEquiv
  let k := (equivalence (2*r+1) (by omega)).trans
    (q.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl Clock))
  exact k.trans ((Equiv.swap (k (southPoint _)).1 false).toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl Clock))

abbrev oddRegions (r : ℕ) := circleRegions (oddCoordinates r)
@[simp] theorem odd_preferred (r : ℕ) : (oddRegions r).preferred=false := by
  change (oddCoordinates r (southPoint _)).1=false
  exact Equiv.swap_apply_left _ _

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.annulus
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.oddRegions
