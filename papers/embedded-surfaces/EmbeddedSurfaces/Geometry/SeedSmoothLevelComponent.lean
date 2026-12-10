import EmbeddedSurfaces.Geometry.SeedSmoothLevelNarrow
import EmbeddedSurfaces.Geometry.SeedLevelOrbitCircle

/-! A smooth intrinsic annulus through each regular point, realizing its
entire connected component, with arbitrarily narrow open support. -/
noncomputable section
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel
variable {g : ℕ} (D : Data g)

/-- The entire connected component through a prescribed point is the middle
circle of an actual smooth annular chart in the seed. Both choices of
coorientation are available; here the scalar function decreases across it. -/
theorem component_annulus (p : D.Curve) (U : Set (surface g)) (oU : IsOpen U)
    (inside : toSurface D '' connectedComponent p ⊆ U) :
    ∃ B : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞,
      B.target=univ ∧ B.source⊆U ∧ B.symm (1,0)=toSurface D p ∧
      range (fun θ : Circle => B.symm (θ,0))=toSurface D '' connectedComponent p ∧
      ∀θ : Circle, StrictAnti (fun t => D.f (B.symm (θ,t)).val) := by
  let : Nonempty D.Curve := ⟨p⟩
  obtain ⟨r,A,hr,full,_,core,level⟩ := bicollar_within D univ isOpen_univ fun _ => mem_univ _
  obtain ⟨c,base,inj,loc,comp⟩ := Orbit.traversal D p
  let S:=annulus_of_traversal c loc inj A true
  have trace (θ : Circle) : S.symm (θ,0)=toSurface D (c θ) := by
    rw [annulus_value]; simpa using core (c θ)
  have sup (θ : Circle) : S.symm (θ,0)∈U := trace θ ▸ inside ⟨c θ,comp ▸ mem_range_self θ,rfl⟩
  obtain ⟨b,B,hb,onto,small,_,formula⟩ := narrow S (annulus_onto c loc inj A full true) U oU sup
  have same (θ : Circle) : B.symm (θ,0)=toSurface D (c θ) := by
    rw [formula,OpenPartialHomeomorph.univBall_apply_zero,trace]
  refine ⟨B,onto,small,(same 1).trans (congrArg (toSurface D) base),?_,?_⟩
  · ext x
    constructor
    · rintro ⟨θ,rfl⟩
      exact ⟨c θ,comp ▸ mem_range_self θ,(same θ).symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨θ,rfl⟩ := (comp.symm ▸ hz : z∈range c)
      exact ⟨θ,same θ⟩
  · intro θ a b' hab
    change D.f (B.symm (θ,b')).val < D.f (B.symm (θ,a)).val
    rw [formula,formula]
    exact descends c loc inj A hr level θ (compression_strictMono hb hab)

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.component_annulus
