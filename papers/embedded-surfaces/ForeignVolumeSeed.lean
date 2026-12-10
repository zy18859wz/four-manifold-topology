import ForeignParitySeed
import KnotCoverDegree

/-! Volume-separated target labels on the actual prepared seed. -/
noncomputable section
open Function CategoryTheory
namespace EmbeddedSurfaces.Geometry.Seed.ForeignVolumeSeed
open MarkedParitySeed FillTransport Rim Rim.Cutoff Rim.History KnotAbelianization RecognizedTower
local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation

/-- Topological and metric facts about the source and target knot exterior.
The two compact-cover comparisons enter separately, allowing volume rigidity
to identify the compact cover with the group of the source. -/
structure Comparison (K F : Type) [Group K] [Group F] where
  source : TopPair.{0}
  target : TopCat.{0}
  hausdorffPoints : T1Space target
  fundamental : KnotCoverDegree.H₃ source
  sourceVolume : ℝ
  targetVolume : ℝ
  positive : 0<targetVolume
  greater : sourceVolume<targetVolume
  covers : ∀ i : K →* F, Injective i → ∃ L : KnotCoverDegree.Lift source target i,
    KnotCoverDegree.boundaryDegree L.lift fundamental≠0 ∧
    (¬CompactSpace L.coverPair.fst → Subsingleton (KnotCoverDegree.H₃ L.coverPair)) ∧
    (i.range.FiniteIndex → ∃ v : ℝ, sourceVolume=v ∧ v=(i.range.index:ℝ)*targetVolume)

theorem excludes {K F : Type} [Group K] [Group F] (D : Comparison K F) : ¬∃ i : K →* F, Injective i := by
  letI := D.hausdorffPoints
  apply KnotCoverDegree.no_embedding D.source D.target D.fundamental D.sourceVolume D.targetVolume D.positive D.greater
  intro i hi
  obtain ⟨L,h,nc,vol⟩ := D.covers i hi
  refine ⟨L,h,nc,fun fin => ?_⟩
  obtain ⟨_,a,b⟩ := vol fin
  exact a.trans b

theorem all_genera (k : LongArc) (s : Cutoff k) (T : FramedTube s) (inf : orderOf (longitude T)=0)
    (facts : EvenReflectKnot.LocalFacts s) (g : ℕ) (hg : 3≤g) :
    ∃ (B : Embedded (closedSurface g (by omega)) S₄) (u : surface g) (b : Band g) (p : Path u (b.core 1)),
      Prepared (g:=g) (by omega) B u b p ∧ ∀ F : MarkedGroup.{0},
        (∃ x y : commutator F.carrier, ¬Commute x y) →
        Comparison (EvenReflectKnot.localGroup s) F.carrier →
        DiskUnmarkedAbsence.All (Exterior B u) F := by
  obtain ⟨B,u,b,p,prep,absent⟩ := ForeignParitySeed.all_genera k s T inf facts g hg
  exact ⟨B,u,b,p,prep,fun F h D => absent F h (excludes D)⟩

end EmbeddedSurfaces.Geometry.Seed.ForeignVolumeSeed
#print axioms EmbeddedSurfaces.Geometry.Seed.ForeignVolumeSeed.excludes
#print axioms EmbeddedSurfaces.Geometry.Seed.ForeignVolumeSeed.all_genera
