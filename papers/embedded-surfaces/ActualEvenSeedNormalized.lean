import EmbeddedSurfaces.Geometry.RimPositivePushOff
import MarkedSmoothAnnulus
import OrientedEvenAnnuliNormalized
import EmbeddedSurfaces.Geometry.SeedPhysicalVerticalMarks

/-! The actual even seed. The smoothing, based slope, crossing, and both
marked pages are obtained on the existing polynomial parameter surface.
Only the framed local knots and their peripheral tests are inputs. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace EmbeddedSurfaces.Geometry.Seed.ActualEvenSeedNormalized
open Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base
/-- The parameter of this normalized vertical construction is the marked
polynomial surface, so its explicit filling chain can be used in subsequent surgery. -/
theorem construct_on_model (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
    (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (χK : Loops _ (s.normalCircle 1) →* Zc)
    (positive : χK (meridian s.normalCircle 1)=.ofAdd 1)
    (zero : χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1)
    (infinite : orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0) :
    ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), F.surface=closedSurface (2*r) (by omega) ∧ HasGenus F.surface (2*r) ∧
      ∃ (B : ProductTube F.parametrization) (q : F.surface.carrier),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      Injective (onLoops (B.unitSection (.const _ 1)) q) ∧
      Rim.SuccessorCharacter.Normalized (Boundary.meridian B.boundary q) (onLoops (B.unitSection (.const _ 1)) q)
        ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1)))) := by
  let g:=2*r
  have hg : 0<g := by dsimp [g]; omega
  let old := EvenVertical.preliminarySurface r p L arcs (integralOrientation g hg) fourSphereOrientation
  let β := strip hg 0 angleEquiv.symm
  obtain ⟨D,χ,fwd,inv,_,_,ready⟩ := OrientedEvenAnnuli.injective_from_annulus_normalized r hr p L arcs ss ts marks pos inf
  obtain ⟨M⟩ := AnnulusSeparator.realization hg 0 angleEquiv.symm s.d s.hd
  let c := TubeBlock.coordinates (F:=old) M.chart M.onto D fwd inv s
  have eqn : c.annulus=M.chart := rfl
  obtain ⟨lo,supp⟩ := southern hg angleEquiv.symm (starting_point hg)
  obtain ⟨a,b,ha,hb,cross,_,core⟩ := marked_endpoints (F:=old) s β (strip_embedding hg 0 _) M c eqn
    (starting_point hg) lo (Horizontal.lambda g) supp
  have hu (x) := outside_access (F:=old) s β M c eqn (x:=Horizontal.upper g x)
    (fun z hz => (strip_pages hg 0 angleEquiv.symm z hz x).1)
  have hv (x) := outside_access (F:=old) s β M c eqn (x:=Horizontal.lower g x)
    (fun z hz => (strip_pages hg 0 angleEquiv.symm z hz x).2)
  let B := nextTube c s D T (TubeBlock.aligned (F:=old) M.chart M.onto D fwd inv s)
  refine ⟨c.replacement k,rfl,closedSurface_hasGenus g hg,B,Horizontal.upper g (south g),?_⟩
  exact ready M.chart M.onto k s T 1 a b hu hv (fun t => (ha t).1) (fun t => (hb t).1)
    cross.symm (core.trans (main_word hg)) χK positive zero infinite

theorem construct (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
    (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (χK : Loops _ (s.normalCircle 1) →* Zc)
    (positive : χK (meridian s.normalCircle 1)=.ofAdd 1)
    (zero : χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1)
    (infinite : orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0) :
    ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), HasGenus F.surface (2*r) ∧
      ∃ (B : ProductTube F.parametrization) (q : F.surface.carrier),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      Injective (onLoops (B.unitSection (.const _ 1)) q) ∧
      Rim.SuccessorCharacter.Normalized (Boundary.meridian B.boundary q) (onLoops (B.unitSection (.const _ 1)) q)
        ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1)))) := by
  obtain ⟨F,_,rest⟩ := construct_on_model r hr p L arcs ss ts marks pos inf k s T χK positive zero infinite
  exact ⟨F,rest⟩

theorem construct_signed (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
    (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (χK : Loops _ (s.normalCircle 1) →* Zc)
    (positive : χK (meridian s.normalCircle 1)=.ofAdd 1)
    (zero : χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1)
    (infinite : orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0)
    (localCyclicity : (∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1)))) :
    ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), HasGenus F.surface (2*r) ∧
      ∃ (B : ProductTube F.parametrization) (q : F.surface.carrier),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      Injective (onLoops (B.unitSection (.const _ 1)) q) ∧
      ∃ e : Group.Abelianization (Loops _ ((B.unitSection (.const _ 1)) q)) ≃* Zc,
        e (Group.Abelianization.of (Boundary.meridian B.boundary q))=.ofAdd 1 ∧
        (∀ x, Group.Abelianization.of ((onLoops (B.unitSection (.const _ 1)) q) x)=1) ∧
        (onLoops (B.unitSection (.const _ 1)) q).range ≤ commutator _ ∧
        ∀ η : Loops _ ((B.unitSection (.const _ 1)) q) →* Zc,
          η (Boundary.meridian B.boundary q)=.ofAdd 1 → η=e.toMonoidHom.comp Group.Abelianization.of := by
  obtain ⟨F,genus,B,q,fwd,inv,faithful,normalized⟩ := construct r hr p L arcs ss ts marks pos inf k s T χK positive zero infinite
  exact ⟨F,genus,B,q,fwd,inv,faithful,normalized.signed_abelianization localCyclicity⟩
end EmbeddedSurfaces.Geometry.Seed.ActualEvenSeedNormalized
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualEvenSeedNormalized.construct

#print axioms EmbeddedSurfaces.Geometry.Seed.ActualEvenSeedNormalized.construct_signed

#print axioms EmbeddedSurfaces.Geometry.Seed.ActualEvenSeedNormalized.construct_on_model
