import ActualPolynomialSeeds
import EmbeddedSurfaces.Surface.FillAnnularChain
import EmbeddedSurfaces.Surface.FillOrdered
import EmbeddedSurfaces.Geometry.RimHistoryHNN

/-! The ordered filling chain on the same polynomial parameter surface as
the faithful smooth seed, realized by actual successive smooth replacements. -/
noncomputable section
open Function Set Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Rim RimIncidence History
variable {g : ℕ} (hg : 2≤g)
local notation "Sg" => closedSurface g (by omega)
abbrev ChainCharts (g : ℕ) := Fin (2*g) → PartialDiffeomorph (𝓡 2) annulusModel (surface g) Annulus ∞
variable (knots : Fin (2*g) → LongArc) (s : ∀ i, Cutoff (knots i)) (T : ∀ i, FramedTube (s i))

/-- The prescribed sequence uses the input knots in index order and their
preferred zero-character framings. The sites belong to the very same surface. -/
def chainSites (B : ChainCharts g) (full : ∀ i,(B i).target=univ) : List (Site (closedSurface g (by omega))) :=
  List.ofFn fun i => (show FramedSite (closedSurface g (by omega)) from ⟨B i,full i,knots i,s i,T i⟩).site

/-- A genuine geometric rim history along the full initial filling chain.
One smooth seed and one list of intrinsic charts work for every prefix;
the longitude normalization of each new knot is constructed internally. -/
theorem actual_history {J : ClassicalKnot} (P : FramedPresentation J)
    (inc : OrientedCap.IncompressiblePeriphery J) (U : Fin (2*g) → Set (surface g))
    (op : ∀ i, IsOpen (U i)) (inside : ∀ i,range (curve i)⊆U i) :
    ∃ (Z : Embedded (closedSurface g (by omega)) (roundSphere 4 (by decide) fourSphereOrientation))
      (q : surface g) (D : ChainCharts g) (full : ∀ i,(D i).target=univ),
      (∀ i, (D i).source⊆U i ∧ (D i).symm (1,0)=curve i 1 ∧
        range (fun z : Circle => (D i).symm (z,0))=range (curve i)) ∧
      (∀ n : ℕ, let E := Z.perform ((chainSites hg knots s T D full).take n)
        Injective (E.push q) ∧ E.NormalizedAt q ∧
        (integralHomology 1).map (TopCat.ofHom E.section)=0) := by
  obtain ⟨Z,q,faith,norm⟩ := PolynomialSeed.all_genera P inc g (by omega)
  obtain ⟨D,h⟩ := smooth_annuli g U op inside
  refine ⟨Z,q,D,fun i => (h i).1,fun i => (h i).2,fun n => ?_⟩
  let a := (chainSites hg knots s T D (fun i => (h i).1)).take n
  let E := Z.perform a
  have nn := Z.normalized_history q a norm
  exact ⟨Z.faithful_history q a faith,nn,section_first_homology_zero E.surfaceIn E.tube q nn.choose_spec.2⟩

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.chainSites
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.actual_history
