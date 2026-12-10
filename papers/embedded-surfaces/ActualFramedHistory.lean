import PresentedClassicalSeeds
import EmbeddedSurfaces.Geometry.RimSurgeryHistory

/-! Apply the full finite-history construction to the actual smooth
parity seeds. Site data are intrinsic charts and arbitrary framed knots.
Their signed meridian and zero longitude are calculated internally. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence KnotAbelianization
variable {S : ClosedOriented 2}
/-- Local input before choosing a longitude normalization. -/
structure FramedSite (S : ClosedOriented 2) where
  chart : PartialDiffeomorph (𝓡 2) annulusModel S.carrier Annulus ∞
  full : chart.target=univ
  knot : LongArc
  cutoff : Cutoff knot
  tube : FramedTube cutoff

def FramedSite.site (a : FramedSite S) : Site S :=
  ⟨a.chart,a.full,a.knot,a.cutoff,preferred a.tube,centerEquiv a.tube,center_positive a.tube,longitude_null a.tube⟩

/-- The same embedded seed works for every finite sequence of intrinsic
smooth annuli and input knots. The surfaces at every prefix are actual
smooth replacements. Their push-offs are faithful and induce zero on H₁. -/
theorem from_seed {g : ℕ} (seed : Seed.FramedSeedGroups.FaithfulSeed g) :
    ∃ (S : ClosedOriented 2) (B : Embedded S (roundSphere 4 (by decide) fourSphereOrientation))
      (q : S.carrier), HasGenus S g ∧ ∀ sites : List (FramedSite S),
        let Z := B.perform (sites.map FramedSite.site)
        Injective (Z.push q) ∧ Z.NormalizedAt q ∧
        (integralHomology 1).map (TopCat.ofHom Z.section)=0 := by
  obtain ⟨F,genus,D,q,fw,bw,faithful,_,e,pos,null,_,_⟩ := seed
  let B : Embedded F.surface _ := ⟨F.parametrization,F.embedded,D,fw,bw⟩
  refine ⟨F.surface,B,q,genus,fun sites => ?_⟩
  let a := sites.map FramedSite.site
  let Z := B.perform a
  have norm := B.normalized_history q a ⟨e,pos,null⟩
  have vanish := norm.choose_spec.2
  exact ⟨B.faithful_history q a faithful,norm,section_first_homology_zero Z.surfaceIn Z.tube q vanish⟩

theorem classical_histories {K : ClassicalKnot} (P : FramedPresentation K)
    (inc : OrientedCap.IncompressiblePeriphery K) (g : ℕ) (hg : 0<g) :
    ∃ (S : ClosedOriented 2) (B : Embedded S (roundSphere 4 (by decide) fourSphereOrientation))
      (q : S.carrier), HasGenus S g ∧ ∀ sites : List (FramedSite S),
        let Z := B.perform (sites.map FramedSite.site)
        Injective (Z.push q) ∧ Z.NormalizedAt q ∧
        (integralHomology 1).map (TopCat.ofHom Z.section)=0 :=
  from_seed (Seed.PresentedClassicalSeeds.all_genera P inc g hg)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.FramedSite.site
#print axioms EmbeddedSurfaces.Geometry.Rim.History.from_seed
#print axioms EmbeddedSurfaces.Geometry.Rim.History.classical_histories
