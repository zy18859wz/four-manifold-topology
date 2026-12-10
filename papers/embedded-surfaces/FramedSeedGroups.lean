import FramedEvenSeed
import ActualOddSeedNormalized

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
theorem odd (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r+1) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (initial : ∀ i, orderOf (longitude (ts i))=0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s) (vertical : orderOf (longitude T)=0)
    (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂) (exceptional : orderOf (longitude T₂)=0) :
    FaithfulSeed (2*r+1) := by
  obtain ⟨F,genus,B,q,fwd,inv,faithful,e,epos,null,derived,unique⟩ :=
    ActualOddSeedNormalized.construct_signed r p L arcs ss ts (fun i => endCharacter (ts i))
      (fun i => end_positive (ts i)) initial k s (preferred T) k₂ s₂ (preferred T₂)
      (centerCharacter T) (centerCharacter T₂) (center_positive T) (center_positive T₂)
      (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical)
      (longitude_null T₂) (((BasedDiskGroup.toCenter s₂).orderOf_eq _).trans exceptional)
      ⟨fun i => (endEquiv (ts i)).isCyclic.mpr inferInstance,(centerEquiv T).isCyclic.mpr inferInstance,
        (centerEquiv T₂).isCyclic.mpr inferInstance⟩
  exact ⟨F,genus,B,q,fwd,inv,faithful,section_first_homology_zero F B q null,e,epos,null,derived,unique⟩

/-- A single framed long knot with infinite-order preferred longitude
suffices for all the preliminary disk and vertical replacements. -/
theorem all_positive_genera (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (infinite : orderOf (longitude T)=0) (g : ℕ) (hg : 0<g) : FaithfulSeed g := by
  by_cases h : g%2=0
  · have hn : 2*(g/2)=g := by omega
    exact hn ▸ even_from_one_knot (g/2) (by omega) k s T infinite
  · have hn : 2*(g/2)+1=g := by omega
    exact hn ▸ odd (g/2) pole chart (fun _ => k) (fun _ => s) (fun _ => T) (fun _ => infinite)
      k s T infinite k s T infinite

end EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups
#print axioms EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups.odd

#print axioms EmbeddedSurfaces.Geometry.Seed.FramedSeedGroups.all_positive_genera
