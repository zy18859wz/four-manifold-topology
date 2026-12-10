import DiskRoofPositive
import DiskPairInitial
import FramedSeedGroups
import EmbeddedSurfaces.Geometry.SeedEvenMeridianMark

/-! The first even circuit in the actual smoothly realized rim complement. -/
noncomputable section
set_option maxRecDepth 6500
set_option quotPrecheck false
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace EmbeddedSurfaces.Geometry.Seed.PositiveEvenDiskMarking
open EvenVertical PageCover Rim.KnotAbelianization Rim.Cutoff Amalgam Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base

variable (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (k : LongArc) (s : Cutoff k) (T : FramedTube s)
local notation "g₀" => 2*r
local notation "o₀" => integralOrientation g₀ (by omega)
local notation "pre" => EvenVertical.preliminarySurface r p A arcs o₀ fourSphereOrientation
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "x₀" => south g₀
local notation "q₀" => up x₀
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)
local notation "K₁" => preferred T

include hr in
theorem realized (initial : ∀ i, orderOf (longitude (ts i))=0)
    (vertical : orderOf (longitude T)=0) :
    ∃ (D : ProductTube (DiskHistory.preliminary p A arcs))
      (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
      (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
      (M : Realization (strip (show 0<g₀ by omega) 0 angleEquiv.symm) s.d),
      let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fwd rev s
      let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s
      let B := nextTube c s D K₁ h
      ∃ (a : Path q₀ (entry c s 1)) (hu : ∀ y, up y∈access c s),
        EvenFirstImage.CommonMarking r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu ∧
        EvenAxisMarking.EdgeData r p A arcs o₀ fourSphereOrientation c s D h 1 a ∧
        DiskRoofPositive p A arcs ss D q₀ ∧
        EvenMeridianMark.OldData r p A arcs o₀ fourSphereOrientation c s D h 1 a hr ∧
        (∀ (i j : Fin g₀), i≠j → FreeBoundary.RootFree
           (VerticalInitial.upperPush g₀ p A arcs D (EvenFirstWord.pageLetter i false * EvenFirstWord.pageLetter j true))) ∧
        Injective (onLoops (B.unitSection (.const _ 1)) q₀) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target := by
  let g:=2*r
  have hg : 0<g := by dsimp [g]; omega
  let old := EvenVertical.preliminarySurface r p A arcs (integralOrientation g hg) fourSphereOrientation
  let β := strip hg 0 angleEquiv.symm
  obtain ⟨D,χ,fwd,inv,fiber,⟨roofPath,roofSign⟩,same,faithful,null,primitive⟩ := DiskPairInitial.smooth_root_pages g hg p A arcs ss ts
    (fun i => endCharacter (ts i)) (fun i => end_positive (ts i)) initial (integralOrientation g hg) fourSphereOrientation
  obtain ⟨M⟩ := AnnulusSeparator.realization hg 0 angleEquiv.symm s.d s.hd
  let c := TubeBlock.coordinates (F:=old) M.chart M.onto D fwd inv s
  have eqn : c.annulus=M.chart := rfl
  obtain ⟨lowerPoint,supp⟩ := southern hg angleEquiv.symm (starting_point hg)
  obtain ⟨a,b,ha,hb,cross,_,core⟩ := marked_endpoints (F:=old) s β (strip_embedding hg 0 _) M c eqn
    (starting_point hg) lowerPoint (Horizontal.lambda g) supp
  have hu (x) := outside_access (F:=old) s β M c eqn (x:=Horizontal.upper g x)
    (fun z hz => (strip_pages hg 0 angleEquiv.symm z hz x).1)
  have hv (x) := outside_access (F:=old) s β M c eqn (x:=Horizontal.lower g x)
    (fun z hz => (strip_pages hg 0 angleEquiv.symm z hz x).2)

  let h := TubeBlock.aligned (F:=old) M.chart M.onto D fwd inv s
  have reg := nextTube_smooth c s D K₁ h fwd inv
  refine ⟨D,fwd,inv,M,a,hu,?_,?_,⟨roofPath,χ,fiber,roofSign⟩,?_,primitive,?_,reg.1,reg.2⟩
  · exact EvenFirstImage.marked r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a b hu hv
      (fun t => (ha t).1) (fun t => (hb t).1) (Quotient.sound cross.symm) (DFunLike.congr_fun same)
  · let e := oldMark c s D h 1 a
    apply EvenAxisMarking.edges r p A arcs o₀ fourSphereOrientation c s D h 1 a hr (χ.comp e.toMonoidHom)
    · exact (congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber
    · exact e.symm.injective.comp faithful
    · intro z; exact (congrArg χ (e.apply_symm_apply _)).trans (null z)
    · apply e.eq_symm_apply.mpr
      exact (pushes_slope c s D h 1 a).trans (congrArg (onLoops (D.unitSection (.const _ 1)) q₀) (core.trans (main_word hg)))
  · let e := oldMark c s D h 1 a
    refine ⟨χ.comp e.toMonoidHom,?_,?_,?_,?_⟩
    · exact (congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber
    · exact e.symm.injective.comp faithful
    · intro z; exact (congrArg χ (e.apply_symm_apply _)).trans (null z)
    · apply e.eq_symm_apply.mpr
      exact (pushes_slope c s D h 1 a).trans (congrArg (onLoops (D.unitSection (.const _ 1)) q₀) (core.trans (main_word hg)))
  · let e := oldMark c s D h 1 a
    let former₀ := former r p A arcs o₀ fourSphereOrientation c s D h 1 a
    let U := former₀.comp (onLoops up x₀)
    let V := former₀.comp (mapBasedLoops lo down)
    have same' : V=U := congrArg (fun j => e.symm.toMonoidHom.comp j) same
    have hz (x) : (χ.comp e.toMonoidHom) (U x)=1 := (congrArg χ (e.apply_symm_apply _)).trans (null x)
    let γ := evenBoundaryIso r hr
    have sl : oldSlope c s=U (γ (.ofAdd 1) : Loops (Page g₀) x₀) := by
      apply e.injective
      rw [show e (U (γ (.ofAdd 1)))=((onLoops (D.unitSection (.const _ 1)) q₀).comp (onLoops up x₀)) (γ (.ofAdd 1)) from e.apply_symm_apply _,even_generator]
      exact (pushes_slope c s D h 1 a).trans (congrArg (onLoops (D.unitSection (.const _ 1)) q₀) (core.trans (main_word hg)))
    have inc := section_injective r hr p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu hv b
      (fun t => (ha t).1) (fun t => (hb t).1) cross.symm γ (χ.comp e.toMonoidHom) (centerCharacter T)
      same' (e.symm.injective.comp faithful) hz ((congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber)
      sl (center_positive T) (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical)
    let H := nextHomotopy c s D K₁ h
    let b₀ := Path.Homotopic.Quotient.mk (H.evalAt q₀)
    have eqn (z : Loops (surface g₀) q₀) : onLoops (sectionMap c s D K₁ h) q₀ z =
        mapBasedLoops _ b₀ z := by
      have he := Based.homotopy H q₀ b₀ z
      rw [Path.Homotopic.Quotient.trans_symm] at he
      exact (Based.based_refl _ q₀ z).symm.trans he
    intro x y he
    exact inc ((eqn x).trans ((congrArg (rebase (H.evalAt q₀)) he).trans (eqn y).symm))

end EmbeddedSurfaces.Geometry.Seed.PositiveEvenDiskMarking
#print axioms EmbeddedSurfaces.Geometry.Seed.PositiveEvenDiskMarking.realized
