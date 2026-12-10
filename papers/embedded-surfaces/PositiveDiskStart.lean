import DiskRoofPositive
import DiskOverlapSign

/-! The geometrically constructed preliminary tube has a single normalization
in which every access to the last disk overlap reads positively. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Seed.PositiveDiskStart
open Rim Rim.History Rim.Cutoff KnotAbelianization RimIncidence PageBoundary ProductMarking
open FramedSeedGroups MixedHistoryAlexander PhysicalLaurent Alexander
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base

variable {g : ℕ} (hg : 0<g) (arcs : Fin g → LongArc) (ss : ∀ i, Cutoff (arcs i))
variable (ts : ∀ i, FramedTube (ss i))
local notation "q" => Horizontal.upper g (south g)
local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation
local notation "pre" => DiskHistory.preliminary pole chart arcs
local notation "pair" => DiskAssembly.terminalMeridian pole chart arcs (integralOrientation g hg) fourSphereOrientation ss hg

private theorem from_page (x : Loops (surface g) q) : ∃ y : Loops (Page g) (south g),
    onLoops BoundaryDual.inclusion q (onLoops (Horizontal.upper g) (south g) y)=onLoops BoundaryDual.inclusion q x := by
  let e := PageWords.solidMap (actual g) (south g) (BoundaryDual.inclusion q) 1 (.refl _)
  obtain ⟨y,eqn⟩ := e.surjective (onLoops BoundaryDual.inclusion q x)
  refine ⟨y,?_⟩
  change PageWords.solidMap (actual g) (south g) _ _ _ y = _ at eqn
  have f := PageWords.solidMap_apply (actual g) (south g) (BoundaryDual.inclusion q) 1 (.refl _) y
  have t := Based.based_refl (PageWords.slice (actual g) 1) (south g) y
  exact (onLoops_comp (Horizontal.upper g) BoundaryDual.inclusion (south g) y).symm.trans
    (t.symm.trans (f.symm.trans eqn))

private theorem identity_loop {X : Type} [TopologicalSpace X] (x : X) (z : Loops X x) :
    (loopEquiv (Homeomorph.refl X).toHomotopyEquiv x).symm z = z := by
  apply (loopEquiv (Homeomorph.refl X).toHomotopyEquiv x).symm_apply_eq.mpr
  symm
  apply toPathClass_injective
  change (toPathClass z).map (ContinuousMap.id X) = toPathClass z
  generalize toPathClass z = a
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl

def framed (D : ProductTube pre)
    (fw : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
    (bw : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target) :
    Embedded (closedSurface g hg) S₄ := ⟨pre,DiskHistory.preliminary_embedding pole chart arcs,D,fw,bw⟩

theorem initial (u : surface g) (D : ProductTube pre)
    (fw : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
    (bw : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
    (roofSign : DiskRoofPositive pole chart arcs ss D u)
    (n : (framed hg arcs D fw bw).NormalizedAt u)
    (a : Path (pair).1 (diskPoint hg arcs (framed hg arcs D fw bw) rfl u)) :
    InitialSign hg arcs ss (framed hg arcs D fw bw) rfl u n a := by
  obtain ⟨roof,χ,pos,m⟩ := roofSign
  have eqn := PositiveAbelianization.unique_character (generated (framed hg arcs D fw bw) u n) χ pos
  obtain ⟨i,ev⟩ := DiskOverlapSign.value pole chart arcs ss (integralOrientation g hg) fourSphereOrientation hg χ roof a
  apply (DFunLike.congr_fun eqn _).symm.trans
  change χ ((loopEquiv (Homeomorph.refl _).toHomotopyEquiv _).symm ((RoofStep.rebase a).symm (pair).2))=_
  rw [identity_loop]
  exact ev.trans (m i)

/-- The actual preliminary embedding with its smooth framed product tube,
the signed normalization of its whole section and the positive overlap
test for every access. Both horizontal pages have the very same push. -/
theorem realized (inf : ∀ i, orderOf (longitude (ts i))=0) :
    ∃ (B : Embedded (closedSurface g hg) S₄) (origin : B.map = pre) (n : B.NormalizedAt q),
      (∀ a : Path (pair).1 (diskPoint hg arcs B origin q), InitialSign hg arcs ss B origin q n a) ∧
      (B.push q).comp (onLoops (Horizontal.upper g) (south g)) =
        (B.push q).comp (mapBasedLoops (Horizontal.lower g) (.mk (Horizontal.lambda g))) ∧
      Injective ((B.push q).comp (onLoops (Horizontal.upper g) (south g))) := by
  obtain ⟨D,χ,fw,bw,pos,⟨roof,m⟩,same,faithful,null,solid⟩ :=
    VerticalInitial.smooth_initial_pages_oriented g hg pole chart arcs ss ts
      (fun i => endCharacter (ts i)) (fun i => end_positive (ts i)) inf (integralOrientation g hg) fourSphereOrientation
  let B : Embedded (closedSurface g hg) S₄ := ⟨pre,DiskHistory.preliminary_embedding pole chart arcs,D,fw,bw⟩
  have cyc := DiskSeedStart.cyclic hg pole chart arcs ss ts (integralOrientation g hg) fourSphereOrientation (B.section q)
  let e := SuccessorCharacter.signed χ _ pos cyc
  have norm : B.NormalizedAt q := by
    refine ⟨e,pos,fun x => e.injective ?_⟩
    rw [map_one]
    change χ (B.push q x)=1
    obtain ⟨y,z⟩ := from_page x
    let w := onLoops (Horizontal.upper g) (south g) y
    have one : onLoops BoundaryDual.inclusion q (x*w⁻¹)=1 := by rw [map_mul,map_inv,z,mul_inv_cancel]
    have ker := solid (x*w⁻¹) one
    change B.push q (x*w⁻¹)=1 at ker
    rw [map_mul,map_inv,mul_inv_eq_one] at ker
    exact (congrArg χ ker).trans (null y)
  refine ⟨B,rfl,norm,fun a => ?_,same.symm,faithful⟩
  exact initial hg arcs ss q D fw bw ⟨roof,χ,pos,m⟩ norm a

/-- The initial overlap test is discharged on one smooth, normalized geometric
seed for every subsequent history and every positively marked terminal cover. -/
theorem all_sites (inf : ∀ i, orderOf (longitude (ts i))=0) :
    ∃ (B : Embedded (closedSurface g hg) S₄) (origin : B.map = pre) (n : B.NormalizedAt q),
      (∀ a : Path (pair).1 (diskPoint hg arcs B origin q), InitialSign hg arcs ss B origin q n a) ∧
      ∀ (D : ∀ i, DiskAssembly.SignedKnot arcs ss i) (ls : List (Site (closedSurface g hg)))
        (Q : SignedCover (B.perform ls)),
        Q.inCoordinates (Q.atPoint ((B.perform ls).section q))
          (Boundary.meridian (B.perform ls).tube.boundary q)=.ofAdd 1 →
        Nonempty (Q.AlexanderModule ≃ₗ[LaurentPolynomial ℤ]
          ((i : Fin g) → (D i).cover.AlexanderModule) × PhysicalLaurent.additions ls) := by
  obtain ⟨B,orig,n,sign,_,_⟩ := realized hg arcs ss ts inf
  let F := DiskHistory.oriented pole chart arcs (integralOrientation g hg) fourSphereOrientation
    (List.finRange g) (List.nodup_finRange g)
  let : PathConnectedSpace (OpenComplement pre) := surfaceComplement_pathConnected F
  let a := PathConnectedSpace.somePath (pair).1 (diskPoint hg arcs B orig q)
  exact ⟨B,orig,n,sign,fun D ls Q last => ⟨MixedHistoryAlexander.all_sites hg arcs ss D B orig q n a (sign a) ls Q last⟩⟩

end EmbeddedSurfaces.Geometry.Seed.PositiveDiskStart
#print axioms EmbeddedSurfaces.Geometry.Seed.PositiveDiskStart.realized
#print axioms EmbeddedSurfaces.Geometry.Seed.PositiveDiskStart.all_sites
#print axioms EmbeddedSurfaces.Geometry.Seed.PositiveDiskStart.initial
