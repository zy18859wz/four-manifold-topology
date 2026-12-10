import EmbeddedSurfaces.Geometry.RimPositivePushOff
import MarkedSmoothAnnulus
import OrientedOddAnnuliNormalized
import EmbeddedSurfaces.Geometry.SeedPhysicalVerticalMarks
import EmbeddedSurfaces.Geometry.SeedSmoothLevelExceptional

/-! Both smooth annuli of the odd seed are constructed inside distinct
physical vertical strips. The exceptional crossing uses the same marked
access on both pages, including the based conjugation on its upper end. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 2600000
namespace EmbeddedSurfaces.Geometry.Seed.ActualOddSeedNormalized
open Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base Seed.surface Seed.level Seed.profile

/-- The parameter of this normalized vertical construction is the marked
polynomial surface, so its explicit filling chain can be used in subsequent surgery. -/
theorem construct_on_model (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r+1) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
    (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂)
    (χK : Loops _ (s.normalCircle 1) →* Zc) (χT : Loops _ (s₂.normalCircle 1) →* Zc)
    (pk : χK (meridian s.normalCircle 1)=.ofAdd 1) (pt : χT (meridian s₂.normalCircle 1)=.ofAdd 1)
    (zk : χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1)
    (ik : orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0)
    (zt : χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=1)
    (it₂ : orderOf (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=0) :
    ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), F.surface=closedSurface (2*r+1) (by omega) ∧ HasGenus F.surface (2*r+1) ∧
      ∃ (B : ProductTube F.parametrization) (q : F.surface.carrier),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      Injective (onLoops (B.unitSection (.const _ 1)) q) ∧
      Rim.SuccessorCharacter.Normalized (Boundary.meridian B.boundary q) (onLoops (B.unitSection (.const _ 1)) q)
        ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s₂.normalCircle 1)))) := by
  let g:=2*r+1
  have hg : 0<g := by dsimp [g]; omega
  let old := OddVertical.preliminarySurface r p L arcs (integralOrientation g hg) fourSphereOrientation
  let S := strip hg 0 reverseAngle
  let S₂ := strip hg (VerticalAnnuli.second r) oddAngle
  obtain ⟨D,χ,fwd,inv,_,_,ready⟩ := OrientedOddAnnuli.injective_from_annuli_normalized r p L arcs ss ts marks pos inf
  obtain ⟨M⟩ := AnnulusSeparator.realization hg 0 reverseAngle s.d s.hd
  obtain ⟨M₂⟩ := AnnulusSeparator.realization hg (VerticalAnnuli.second r) oddAngle s₂.d s₂.hd
  let c := TubeBlock.coordinates (F:=old) M.chart M.onto D fwd inv s
  have eqn : c.annulus=M.chart := rfl
  let h := TubeBlock.aligned (F:=old) M.chart M.onto D fwd inv s
  let D₁ := nextTube c s D T h
  have reg := nextTube_smooth c s D T h fwd inv
  let c₂ := TubeBlock.coordinates (F:=c.replacement k) M₂.chart M₂.onto D₁ reg.1 reg.2 s₂
  let h₂ := TubeBlock.aligned (F:=c.replacement k) M₂.chart M₂.onto D₁ reg.1 reg.2 s₂
  have eqn₂ : c₂.annulus=M₂.chart := rfl
  obtain ⟨lo,supp⟩ := southern hg reverseAngle (reverse_start hg)
  obtain ⟨a,b,ha,hb,cross,sup,core⟩ := marked_endpoints (F:=old) s S (strip_embedding hg 0 _) M c eqn
    (reverse_start hg) lo (Horizontal.lambda g) supp
  obtain ⟨a₂,b₂,ha₂,hb₂,supp₂,preferred,word⟩ := VerticalWhisker.exceptional_routes r
    (X:=roundSphere 4 (by decide) fourSphereOrientation) (o:=integralOrientation g hg)
    (f:=(c.replacement k).parametrization) (e:=(c.replacement k).embedded) s₂ M₂ c₂ eqn₂
  have hu (x) := outside_access (F:=old) s S M c eqn (x:=Horizontal.upper g x)
    (fun z hz => (strip_pages hg 0 reverseAngle z hz x).1)
  have hv (x) := outside_access (F:=old) s S M c eqn (x:=Horizontal.lower g x)
    (fun z hz => (strip_pages hg 0 reverseAngle z hz x).2)
  have hu₂ (x) := outside_access (F:=c.replacement k) s₂ S₂ M₂ c₂ eqn₂ (x:=Horizontal.upper g x)
    (fun z hz => (strip_pages hg (VerticalAnnuli.second r) oddAngle z hz x).1)
  have hv₂ (x) := outside_access (F:=c.replacement k) s₂ S₂ M₂ c₂ eqn₂ (x:=Horizontal.lower g x)
    (fun z hz => (strip_pages hg (VerticalAnnuli.second r) oddAngle z hz x).2)
  have disj : Disjoint (range S) (range S₂) := different hg 0 reverseAngle (VerticalAnnuli.second r) oddAngle
    (fun e => Nat.zero_ne_one (congrArg Fin.val e))
  have other (x) (hx : x∈range S₂) := outside_access (F:=old) s S M c eqn (x:=x)
    (fun z _ e => disjoint_left.mp disj (e ▸ mem_range_self z) hx)
  have other₂ (x) (hx : x∈range S) := outside_access (F:=c.replacement k) s₂ S₂ M₂ c₂ eqn₂ (x:=x)
    (fun z _ e => disjoint_left.mp disj hx (e ▸ mem_range_self z))
  have miss (t : unitInterval) : route c₂ s₂ 1 a₂ b₂ t∈access c s := by
    obtain (v|⟨v,hv'⟩)|⟨v,hv'⟩ := supp₂ t
    · exact other _ v
    · exact hv' ▸ hu v
    · exact hv' ▸ hv v
  let B := nextTube c₂ s₂ D₁ T₂ h₂
  refine ⟨c₂.replacement k₂,rfl,closedSurface_hasGenus g hg,B,Horizontal.upper g (south g),?_⟩
  exact ready M.chart M.onto k s T 1 a b hu hv (fun t => (ha t).1) (fun t => (hb t).1)
    M₂.chart M₂.onto k₂ s₂ T₂ 1 a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss (fun t => other₂ _ (sup t))
    (Quotient.sound cross.symm) preferred (core.trans (reverse_word hg)) word χK χT pk pt zk ik zt it₂

theorem construct (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r+1) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
    (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂)
    (χK : Loops _ (s.normalCircle 1) →* Zc) (χT : Loops _ (s₂.normalCircle 1) →* Zc)
    (pk : χK (meridian s.normalCircle 1)=.ofAdd 1) (pt : χT (meridian s₂.normalCircle 1)=.ofAdd 1)
    (zk : χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1)
    (ik : orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0)
    (zt : χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=1)
    (it₂ : orderOf (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=0) :
    ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), HasGenus F.surface (2*r+1) ∧
      ∃ (B : ProductTube F.parametrization) (q : F.surface.carrier),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
      Injective (onLoops (B.unitSection (.const _ 1)) q) ∧
      Rim.SuccessorCharacter.Normalized (Boundary.meridian B.boundary q) (onLoops (B.unitSection (.const _ 1)) q)
        ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s₂.normalCircle 1)))) := by
  obtain ⟨F,_,rest⟩ := construct_on_model r p L arcs ss ts marks pos inf k s T k₂ s₂ T₂ χK χT pk pt zk ik zt it₂
  exact ⟨F,rest⟩

theorem construct_signed (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin (2*r+1) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
    (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
    (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
    (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂)
    (χK : Loops _ (s.normalCircle 1) →* Zc) (χT : Loops _ (s₂.normalCircle 1) →* Zc)
    (pk : χK (meridian s.normalCircle 1)=.ofAdd 1) (pt : χT (meridian s₂.normalCircle 1)=.ofAdd 1)
    (zk : χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1)
    (ik : orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0)
    (zt : χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=1)
    (it₂ : orderOf (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=0)
    (localCyclicity : (∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))) ∧
      IsCyclic (Group.Abelianization (Loops _ (s₂.normalCircle 1)))) :
    ∃ F : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation), HasGenus F.surface (2*r+1) ∧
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
  obtain ⟨F,genus,B,q,fwd,inv,faithful,normalized⟩ := construct r p L arcs ss ts marks pos inf k s T k₂ s₂ T₂ χK χT pk pt zk ik zt it₂
  exact ⟨F,genus,B,q,fwd,inv,faithful,normalized.signed_abelianization localCyclicity⟩
end EmbeddedSurfaces.Geometry.Seed.ActualOddSeedNormalized
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualOddSeedNormalized.construct

#print axioms EmbeddedSurfaces.Geometry.Seed.ActualOddSeedNormalized.construct_signed

#print axioms EmbeddedSurfaces.Geometry.Seed.ActualOddSeedNormalized.construct_on_model
