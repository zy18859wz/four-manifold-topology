import VIIIHyperbolicGeometryIndex

/-! Orbit quotients of H³ by subgroups of a modeled lattice are genuine
covering spaces, with the actual subgroup as their fundamental group. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
variable {G : Type} [Group G]

def project (r : G →* (Upper ≃ₜ Upper)) : Upper → Orbit r := Quotient.mk _

private theorem cover_of_proper (r : G →* (Upper ≃ₜ Upper))
    (free : ∀ g x, r g x=x → g=1)
    (proper : ∀ C : Set Upper, IsCompact C → Set.Finite {g : G | ∃ x∈C,r g x∈C}) :
    letI:=action r; IsQuotientCoveringMap (project r) G := by
  letI := action r
  letI : LocallyCompactSpace Upper :=
    (isOpen_lt continuous_const (continuous_apply (2:Fin 3)) : IsOpen {x : Coordinates | 0<x 2}).isOpenEmbedding_subtypeVal.locallyCompactSpace
  letI : ContinuousConstSMul G Upper := ⟨fun g=>(r g).continuous⟩
  letI : IsCancelSMul G Upper := isCancelSMul_iff_eq_one_of_smul_eq.mpr free
  letI : ProperlyDiscontinuousSMul G Upper := properlyDiscontinuousSMul_iff.mpr (by
    intro C D hc hd
    apply (proper (C∪D) (hc.union hd)).subset
    rintro g ⟨y,hy,yD⟩
    obtain ⟨x,xC,rfl⟩:=Set.mem_smul_set.mp hy
    exact ⟨x,Or.inl xC,Or.inr yD⟩)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

namespace Lattice

theorem universal (A : Lattice G) : letI:=action A.rho; IsQuotientCoveringMap (project A.rho) G :=
  cover_of_proper A.rho A.free A.proper

theorem subgroup_universal (A : Lattice G) (H : Subgroup G) :
    letI:=action (A.rho.comp H.subtype); IsQuotientCoveringMap (project (A.rho.comp H.subtype)) H :=
  cover_of_proper (A.rho.comp H.subtype) (fun g p h=>Subtype.ext (A.free g.val p h))
    (fun C hc=>(A.proper C hc).preimage (f:=Subtype.val) Subtype.val_injective.injOn)

/-- Forget the extra marking of an orbit modulo H. -/
def intermediate (A : Lattice G) (H : Subgroup G) : Orbit (A.rho.comp H.subtype) → Orbit A.rho :=
  Quotient.map id (by
    rintro x y ⟨h,eqn⟩
    exact ⟨h.val,eqn⟩)

/-- The quotient by H covers the quotient by the whole lattice, even for
infinite-index and nonnormal H. -/
theorem covering (A : Lattice G) (H : Subgroup G) : IsCoveringMap (A.intermediate H) := by
  letI := action A.rho
  exact A.universal.isCoveringMap_of_comp (A.subgroup_universal H) rfl

/-- The ordinary fundamental group of H³/H at any basepoint is H up to
the opposite-group convention in covering-space monodromy. -/
def subgroupGroup (A : Lattice G) (H : Subgroup G) (p : Orbit (A.rho.comp H.subtype)) :
    FundamentalGroup _ p ≃* H := by
  letI := upper_contractible
  letI := action (A.rho.comp H.subtype)
  let cover:=A.subgroup_universal H
  let points:=cover.surjective p
  exact (cover.fundamentalGroupEquiv ⟨points.choose,points.choose_spec⟩).trans (MulEquiv.inv' H).symm

end Lattice
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.universal
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.subgroup_universal
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.covering
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.subgroupGroup
