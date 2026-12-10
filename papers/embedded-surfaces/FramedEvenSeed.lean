import PushOffZeroHomology
import TubeKnotAbelianization
import ActualEvenSeedNormalized

/-! Actual genus-marked surfaces with a smooth tube and faithful
derived-valued normal push-off, from the infinite order of the preferred
longitudes of the input framed long knots. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups
open Rim Rim.KnotAbelianization RimIncidence
open Group.Abelianization
/-- An oriented smooth surface in the standard sphere with the indicated
genus, smooth product tube, and an injective zero-homology push-off.
Its actual fiber gives the positive generator of the exterior's abelianization. -/
def FaithfulSeed (g : ℕ) : Prop :=
  ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), HasGenus F.surface g ∧
    ∃ (B : ProductTube F.parametrization) (q : F.surface.carrier),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      Injective (onLoops (B.unitSection (.const _ 1)) q) ∧
      (integralHomology 1).map (TopCat.ofHom (B.unitSection (.const _ 1)))=0 ∧
      ∃ e : Group.Abelianization (Loops _ ((B.unitSection (.const _ 1)) q)) ≃* Zc,
        e (of (Boundary.meridian B.boundary q))=.ofAdd 1 ∧
        (∀ x, of (onLoops (B.unitSection (.const _ 1)) q x)=1) ∧
        (onLoops (B.unitSection (.const _ 1)) q).range ≤ commutator _ ∧
        ∀ η : Loops _ ((B.unitSection (.const _ 1)) q) →* Zc,
          η (Boundary.meridian B.boundary q)=.ofAdd 1 → η=e.toMonoidHom.comp of

theorem even (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (initial : ∀ i, orderOf (longitude (ts i))=0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s) (vertical : orderOf (longitude T)=0) :
    FaithfulSeed (2*r) := by
  obtain ⟨F,genus,B,q,fwd,inv,faithful,e,epos,null,derived,unique⟩ :=
    ActualEvenSeedNormalized.construct_signed r hr p L arcs ss ts (fun i => endCharacter (ts i))
      (fun i => end_positive (ts i)) initial k s (preferred T) (centerCharacter T) (center_positive T)
      (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical)
      ⟨fun i => (endEquiv (ts i)).isCyclic.mpr inferInstance,(centerEquiv T).isCyclic.mpr inferInstance⟩
  exact ⟨F,genus,B,q,fwd,inv,faithful,section_first_homology_zero F B q null,e,epos,null,derived,unique⟩

def pole : StandardSphere 4 :=
  let h : (Metric.sphere (0 : Euclid 5) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  ⟨h.choose,h.choose_spec⟩

def chart : Euclid 4 ≃L[ℝ] Puncture.Four := ContinuousLinearEquiv.ofFinrankEq
  (by simp [Euclid,Puncture.Four,Puncture.Three,Module.finrank_prod])

theorem even_from_one_knot (r : ℕ) (hr : 0<r) (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (infinite : orderOf (longitude T)=0) : FaithfulSeed (2*r) :=
  even r hr pole chart (fun _ => k) (fun _ => s) (fun _ => T) (fun _ => infinite) k s T infinite

end EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups
#print axioms EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups.even

#print axioms EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups.even_from_one_knot
