import VIIIHyperbolicGeometryCover
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! The Scott-core and Euler-characteristic alternatives for the subgroup
rank bound. Every core is an actual subset of the associated quotient H³/H;
the Euler assertion is an independent three-manifold statement. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open HyperbolicIndex
variable {G : Type} [Group G]

/-- Compact core inside the actual subgroup cover, including the literal
inclusion used on based fundamental groups. -/
structure Core (A : Lattice G) (H : Subgroup G) where
  region : Set (Orbit (A.rho.comp H.subtype))
  compact : IsCompact region
  hausdorff : T2Space region
  connected : PathConnectedSpace region
  [atlas : ChartedSpace (EuclideanHalfSpace 3) region]
  [smooth : IsManifold (𝓡∂ 3) ∞ region]
  point : region
  inclusion : Bijective (FundamentalGroup.map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(region,Orbit (A.rho.comp H.subtype))) point)

attribute [instance] Core.atlas Core.smooth

def Core.group {A : Lattice G} {H : Subgroup G} (C : Core A H) :
    FundamentalGroup C.region C.point ≃* H :=
  (MulEquiv.ofBijective _ C.inclusion).trans (A.subgroupGroup H C.point.val)

theorem Core.firstBetti_eq {A : Lattice G} {H : Subgroup G} (C : Core A H) :
    firstBetti H=Module.finrank ℤ (Homology 1 C.region) := by
  letI:=C.connected
  let h:=hurewiczHomologyAddEquiv (X:=TopCat.of C.region) C.point
  exact (C.group.symm.abelianizationCongr.toAdditive.trans h).toIntLinearEquiv.finrank_eq

/-- The closed connected components of the *manifold boundary* of a core,
with at least one of genus two or more and no spheres. -/
structure BigBoundary {A : Lattice G} {H : Subgroup G} (C : Core A H) where
  count : ℕ
  genus : Fin count → ℕ
  parametrization : ((𝓡∂ 3).boundary C.region) ≃ₜ (Σ i,Seed.surface (genus i))
  noSphere : ∀ i,1≤genus i
  large : ∃ i,2≤genus i

/-- The three-manifold Euler identity, independent of every group or
hyperbolic structure. Nonempty boundary accounts for the missing top
absolute homology term. -/
def BoundaryEuler : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (n : ℕ) (_ : 0<n) (g : Fin n→ℕ)
    (_ : ((𝓡∂ 3).boundary M) ≃ₜ (Σ i,Seed.surface (g i))),
    2*(1-(Module.finrank ℤ (Homology 1 M):ℤ)+Module.finrank ℤ (Homology 2 M))=
      ∑ i,(2-2*(g i:ℤ))

/-- A smooth compact connected three-manifold has finitely generated π₁. -/
def CompactGeneration : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (p : M), Group.FG (FundamentalGroup M p)

/-- Truncation of finite-volume ends gives a compact core. -/
def LatticeCores : Prop :=
  ∀ (G : Type) [Group G] (A : Lattice G), Nonempty (Core A ⊤)

/-- The compact core and large end in any infinite-index subgroup cover
of a torsion-free finite-volume lattice. None of these data concern the
first homology of the subgroup. -/
def BigEndCores : Prop :=
  ∀ (G : Type) [Group G] (A : Lattice G) (H : Subgroup G),
    Group.FG H → ¬Group.IsSolvable H → ¬H.FiniteIndex →
    ∃ C : Core A H, Nonempty (BigBoundary C)

theorem generated (cores : LatticeCores) (gen : CompactGeneration) (G : Type) [Group G]
    (A : Lattice G) : Group.FG G := by
  obtain ⟨C⟩:=cores G A
  letI:=C.connected
  letI:=C.hausdorff
  letI : CompactSpace C.region := isCompact_iff_compactSpace.mp C.compact
  letI:=gen C.region C.point
  let m := C.group.trans Subgroup.topEquiv
  exact Group.fg_of_surjective (f:=m.toMonoidHom) m.surjective

theorem rank_bound (cores : BigEndCores) (euler : BoundaryEuler) (G : Type) [Group G]
    (A : Lattice G) : InfiniteIndexBetti G := by
  intro H fg ns ni
  obtain ⟨C,⟨B⟩⟩:=cores G A H fg ns ni
  letI:=C.connected
  letI:=C.hausdorff
  letI : CompactSpace C.region := isCompact_iff_compactSpace.mp C.compact
  have nonempty : 0<B.count := by
    obtain ⟨i,_⟩:=B.large
    exact Nat.zero_lt_of_lt i.isLt
  apply betti_of_core (b₂:=Module.finrank ℤ (Homology 2 C.region)) B.genus B.noSphere B.large
  rw [C.firstBetti_eq]
  exact euler C.region B.count nonempty B.genus B.parametrization

theorem index_of_cores (mostow : Mostow) (finiteCores : LatticeCores) (finiteGen : CompactGeneration)
    (big : BigEndCores) (euler : BoundaryEuler)
    (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) :
    Laws Hyperbolic knotVolume o₁ o₃ :=
  index_laws mostow (generated finiteCores finiteGen) (rank_bound big euler) o₁ o₃

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Core.group
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Core.firstBetti_eq
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.generated
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.rank_bound
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.index_of_cores
