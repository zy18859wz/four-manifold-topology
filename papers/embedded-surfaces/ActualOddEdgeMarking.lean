import OddFirstFiber
import FramedSeedGroups
import EmbeddedSurfaces.Geometry.SeedOddAxisMarking

/-! The first odd disk and both page groups in the same actual complement of the two smooth vertical replacements. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 9000000
namespace EmbeddedSurfaces.Geometry.Seed.ActualOddEdgeMarking
open OddVertical PageCover Rim.KnotAbelianization Rim.Cutoff Amalgam Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base Seed.surface Seed.level Seed.profile


variable (r : ℕ) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r+1) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (k : LongArc) (s : Cutoff k) (T : FramedTube s) (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂)
local notation "g₀" => 2*r+1
local notation "o₀" => integralOrientation g₀ (by omega)
local notation "pre" => preliminarySurface r p A arcs o₀ fourSphereOrientation
local notation "up" => Horizontal.upper g₀
local notation "x₀" => south g₀
local notation "q₀" => up x₀
local notation "K₁" => preferred T
local notation "K₂" => preferred T₂
local notation "β" => OddProductDisk.circuit r

/-- A single smooth preliminary tube, two smooth physical annuli, the concrete
access paths used in the pushouts, and computations on the resulting faithful
normal push-off. All longitude entries use the zero-character framing. -/
theorem with_initial (hr : 0<r) (initial : ∀ i, orderOf (longitude (ts i))=0)
    (vertical : orderOf (longitude T)=0) (exceptional : orderOf (longitude T₂)=0) :
    ∃ (D : ProductTube (DiskHistory.preliminary p A arcs))
      (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
      (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
      (M : Realization (strip (show 0<g₀ by omega) 0 reverseAngle) s.d)
      (M₂ : Realization (strip (show 0<g₀ by omega) (VerticalAnnuli.second r) oddAngle) s₂.d),
      let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fwd rev s
      let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s
      let B₁ := nextTube c s D K₁ h
      let reg := nextTube_smooth c s D K₁ h fwd rev
      let c₂ := TubeBlock.coordinates (F:=c.replacement k) M₂.chart M₂.onto B₁ reg.1 reg.2 s₂
      let h₂ := TubeBlock.aligned (F:=c.replacement k) M₂.chart M₂.onto B₁ reg.1 reg.2 s₂
      let B₂ := nextTube c₂ s₂ B₁ K₂ h₂
      ∃ (a : Path q₀ (entry c s 1)) (hu : ∀ y, up y∈access c s)
        (a₂ : Path q₀ (entry (F:=c.replacement k) c₂ s₂ 1)) (hu₂ : ∀ y, up y∈access c₂ s₂),
        OddFirstImage.CommonMarking r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ K₂ h₂ 1 a₂ hu₂ ∧
        OddAxisMarking.EdgeData r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ h₂ 1 a₂ ∧
        OddFirstFiber.ExactEdge r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ h₂ 1 a₂ ∧
        (∃ χ : OldGroup c s →* Zc,
          let f := ((oldMark c s D h 1 a).symm.toMonoidHom.comp (onLoops (D.unitSection (.const _ 1)) q₀)).comp (onLoops up x₀)
          χ (oldMeridian c s)=.ofAdd 1 ∧ Injective f ∧ (∀ z, χ (f z)=1) ∧
          oldSlope c s=f (SeamLongitudes.main g₀ (by omega))⁻¹ ∧ IsCyclic (Group.Abelianization (OldGroup c s))) ∧
        Injective (onLoops (B₂.unitSection (.const _ 1)) q₀) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B₂.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B₂.chart.symm B₂.chart.target := by
  let g:=2*r+1
  have hg : 0<g := by dsimp [g]; omega
  let old := OddVertical.preliminarySurface r p A arcs (integralOrientation g hg) fourSphereOrientation
  let S := strip hg 0 reverseAngle
  let S₂ := strip hg (VerticalAnnuli.second r) oddAngle
  obtain ⟨D,χ,fwd,inv,fiber,⟨roof,_⟩,same,faithful,null,solid⟩ := VerticalInitial.smooth_initial_pages_oriented g hg p A arcs ss ts
    (fun i => endCharacter (ts i)) (fun i => end_positive (ts i)) initial (integralOrientation g hg) fourSphereOrientation
  obtain ⟨M⟩ := AnnulusSeparator.realization hg 0 reverseAngle s.d s.hd
  obtain ⟨M₂⟩ := AnnulusSeparator.realization hg (VerticalAnnuli.second r) oddAngle s₂.d s₂.hd
  let c := TubeBlock.coordinates (F:=old) M.chart M.onto D fwd inv s
  have eqn : c.annulus=M.chart := rfl
  let h := TubeBlock.aligned (F:=old) M.chart M.onto D fwd inv s
  let D₁ := nextTube c s D K₁ h
  have reg := nextTube_smooth c s D K₁ h fwd inv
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
  let B := nextTube c₂ s₂ D₁ K₂ h₂

  have across : Path.Homotopic.Quotient.mk (Horizontal.lambda g) = .mk (route c s 1 a b) := Quotient.sound cross.symm
  have bridge := OddMarkedRoute.letter r
  rw [preferred,across] at bridge
  have start := solid _ (OddBridgeSolid.solid r (.refl q₀))
  let e := oldMark c s D h 1 a
  let K : Alexander.Marking _ := ⟨centerCharacter T,meridian s.normalCircle 1,center_positive T⟩
  have edge := OddAxisMarking.edges r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a b hu hv
    (fun t => (ha t).1) (fun t => (hb t).1) c₂ s₂ h₂ 1 a₂ (χ.comp e.toMonoidHom) K
    ((congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber)
    (e.symm.injective.comp faithful) (fun z => (congrArg χ (e.apply_symm_apply _)).trans (null z))
    rfl (longitude_null T) (core.trans (reverse_word hg)) word
  have common := OddFirstFiber.exact_mark r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a b hu hv
    (fun t => (ha t).1) (fun t => (hb t).1) hr (χ.comp e.toMonoidHom) (centerCharacter T)
    ((congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber) (center_positive T)
    (e.symm.injective.comp faithful) (fun z => (congrArg χ (e.apply_symm_apply _)).trans (null z))
    (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical)
    (core.trans (reverse_word hg)) across (DFunLike.congr_fun same)
  refine ⟨D,fwd,inv,M,M₂,a,hu,a₂,hu₂,?_,?_,?_,?_,?_,(nextTube_smooth c₂ s₂ D₁ K₂ h₂ reg.1 reg.2).1,
    (nextTube_smooth c₂ s₂ D₁ K₂ h₂ reg.1 reg.2).2⟩
  · exact OddFirstImage.marked r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a b hu hv
      (fun t => (ha t).1) (fun t => (hb t).1) c₂ s₂ K₂ h₂ 1 a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss (fun t => other₂ _ (sup t))
      across bridge start (DFunLike.congr_fun same)
  · exact edge
  · exact OddFirstFiber.second_edge r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ h₂ 1 a₂ common edge
  · refine ⟨χ.comp e.toMonoidHom,((congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber),
      e.symm.injective.comp faithful,fun z => (congrArg χ (e.apply_symm_apply _)).trans (null z),?_,?_⟩
    · apply e.eq_symm_apply.mpr
      exact (pushes_slope c s D h 1 a).trans (congrArg (onLoops (D.unitSection (.const _ 1)) q₀) (core.trans (reverse_word hg)))
    · obtain ⟨ab,_,_⟩ := SurfaceFactor.geometric_abelianization p A arcs ss o₀ fourSphereOrientation (fun i => endEquiv (ts i))
        (fun i => end_positive (ts i)) hg
      exact (((e.trans (Rim.RoofStep.rebase roof)).abelianizationCongr).trans ab).isCyclic.mpr (inferInstance : IsCyclic Zc)
  · let e := oldMark c s D h 1 a
    let χ₀ := χ.comp e.toMonoidHom
    let K : Alexander.Marking _ := ⟨centerCharacter T,meridian s.normalCircle 1,center_positive T⟩
    let N : Alexander.Marking _ := ⟨centerCharacter T₂,meridian s₂.normalCircle 1,center_positive T₂⟩
    have propagated := Rim.VerticalMeridian.second_positive c s D K₁ h 1 a (hu x₀) c₂ s₂ h₂ 1 a₂ (centerCharacter T) (center_positive T)
    apply OddVertical.normal_injective r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a b hu hv
      (fun t => (ha t).1) (fun t => (hb t).1) c₂ s₂ K₂ h₂ 1 a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss (fun t => other₂ _ (sup t))
      χ₀ K N (OddPeripheralMarks.mainIso r) (OddPeripheralMarks.otherIso r)
      across bridge
      (solid _ (OddBridgeSolid.solid r (.refl q₀)))
    · intro z; exact congrArg e.symm (DFunLike.congr_fun same z)
    · exact e.symm.injective.comp faithful
    · intro z; exact (congrArg χ (e.apply_symm_apply _)).trans (null z)
    · simpa only [OddPeripheralMarks.main_generator] using core.trans (reverse_word hg)
    · simpa only [OddPeripheralMarks.other_generator] using word
    · exact (congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h 1 a)).trans fiber
    · rfl
    · rfl
    · exact longitude_null T
    · exact ((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical
    · exact longitude_null T₂
    · exact ((BasedDiskGroup.toCenter s₂).orderOf_eq _).trans exceptional
    · exact fun ψ _ hr => propagated ψ hr
theorem realized (hr : 0<r) (initial : ∀ i, orderOf (longitude (ts i))=0)
    (vertical : orderOf (longitude T)=0) (exceptional : orderOf (longitude T₂)=0) :
    ∃ (D : ProductTube (DiskHistory.preliminary p A arcs))
      (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
      (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
      (M : Realization (strip (show 0<g₀ by omega) 0 reverseAngle) s.d)
      (M₂ : Realization (strip (show 0<g₀ by omega) (VerticalAnnuli.second r) oddAngle) s₂.d),
      let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fwd rev s
      let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s
      let B₁ := nextTube c s D K₁ h
      let reg := nextTube_smooth c s D K₁ h fwd rev
      let c₂ := TubeBlock.coordinates (F:=c.replacement k) M₂.chart M₂.onto B₁ reg.1 reg.2 s₂
      let h₂ := TubeBlock.aligned (F:=c.replacement k) M₂.chart M₂.onto B₁ reg.1 reg.2 s₂
      let B₂ := nextTube c₂ s₂ B₁ K₂ h₂
      ∃ (a : Path q₀ (entry c s 1)) (hu : ∀ y, up y∈access c s)
        (a₂ : Path q₀ (entry (F:=c.replacement k) c₂ s₂ 1)) (hu₂ : ∀ y, up y∈access c₂ s₂),
        OddFirstImage.CommonMarking r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ K₂ h₂ 1 a₂ hu₂ ∧
        OddAxisMarking.EdgeData r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ h₂ 1 a₂ ∧
        OddFirstFiber.ExactEdge r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ h₂ 1 a₂ ∧
        Injective (onLoops (B₂.unitSection (.const _ 1)) q₀) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B₂.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B₂.chart.symm B₂.chart.target := by
  obtain ⟨D,fwd,inv,M,M₂,a,hu,a₂,hu₂,stage,edges,common,_,inject,smooth,back⟩ :=
    with_initial r p A arcs ss ts k s T k₂ s₂ T₂ hr initial vertical exceptional
  exact ⟨D,fwd,inv,M,M₂,a,hu,a₂,hu₂,stage,edges,common,inject,smooth,back⟩

end EmbeddedSurfaces.Geometry.Seed.ActualOddEdgeMarking
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualOddEdgeMarking.realized
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualOddEdgeMarking.with_initial
