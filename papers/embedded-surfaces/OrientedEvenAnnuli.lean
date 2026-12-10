import OrientedEvenVertical
import EmbeddedSurfaces.Geometry.RimBlockFromTube
import EmbeddedSurfaces.Geometry.RimTwoBridges
import EmbeddedSurfaces.Geometry.SmoothInverseGauge
import EmbeddedSurfaces.Geometry.SmoothNormalGauge
import EmbeddedSurfaces.Geometry.SeedEvenCore

/-! The actual even vertical implication on the oriented genus-2r model.
An intrinsic smooth annulus supplies its aligned ambient chart. Signed core,
crossing, meridian and local knot hypotheses are explicit. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.OrientedEvenAnnuli
open EvenVertical
open ProductMarking PageBoundary PageCover Horizontal Rim Rim.NormalUpdate Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual Horizontal.base DiskWhiskers.base
variable (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
local notation "ambOrient" => fourSphereOrientation
local notation "n₀" => 2*r
local notation "up" => Horizontal.upper n₀
local notation "low" => Horizontal.lower n₀
local notation "point" => up (south n₀)
local notation "q₀" => Horizontal.base p L arcs ss
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda n₀)
local notation "pre" => DiskHistory.preliminary p L arcs

local notation "boundarySubgroup" => (peripheral (evenRegions r hr) ()).range

private theorem smooth_unit {X : ClosedOriented 4} (F : SurfaceIn X)
    (K B : ProductTube F.parametrization) (q : F.surface.carrier)
    (forward : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ K.chart)
    (inverse : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ K.chart.symm K.chart.target)
    (faithful : Injective (onLoops (B.unitSection (ContinuousMap.const _ 1)) q)) :
    ∃ Z : ProductTube F.parametrization,
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ Z.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ Z.chart.symm Z.chart.target ∧
      Injective (onLoops (Z.unitSection (ContinuousMap.const _ 1)) q) := by
  let collar : C(F.surface.carrier × unitInterval,X.carrier) :=
    ⟨fun z => B.chart (z.1,(z.2.val : ℂ)),B.continuous_chart.comp (continuous_fst.prodMk (by fun_prop))⟩
  have zero (x) : collar (x,0)=F.parametrization x := B.zero x
  have away (x) (t : unitInterval) (ht : 0<t.val) : collar (x,t) ∉ range F.parametrization := by
    rintro ⟨y,hy⟩
    have eqn := (B.chart.isOpenEmbedding B.full).injective ((B.zero y).trans hy)
    have eqz : (0:ℂ)=(t.val:ℂ) := congrArg Prod.snd eqn
    exact ht.ne' (by exact_mod_cast eqz.symm)
  obtain ⟨u,⟨H⟩⟩ := K.section_of_collar collar zero away
  obtain ⟨v,vs,⟨J⟩⟩ := SmoothNormalGauge.representative (n:=2) u
  have start : ProductTube.collarSlice collar away 1 one_pos=B.unitSection (ContinuousMap.const _ 1) := by
    ext x
    rfl
  rw [start] at H
  let P := H.trans (K.gaugeTrack J)
  refine ⟨K.reframe v,K.reframe_smooth forward vs,K.reframe_inverse_smooth v inverse vs,?_⟩
  rw [K.reframe_section]
  intro x y he
  apply faithful
  let b := Path.Homotopic.Quotient.mk (P.evalAt q)
  have eqn (z) : onLoops (B.unitSection (ContinuousMap.const _ 1)) q z=mapBasedLoops (K.unitSection v) b z := by
    have e := Based.homotopy P q b z
    rw [Path.Homotopic.Quotient.trans_symm] at e
    exact (Based.based_refl _ q z).symm.trans e
  exact (eqn x).trans ((congrArg (rebase (P.evalAt q)) he).trans (eqn y).symm)

local notation "surface₀" => preliminarySurface r p L arcs (integralOrientation (2*r) (by omega)) ambOrient

include hr pos inf in
theorem injective_from_annulus :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) point) →* Zc),
      ∃ (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
        (inv : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target),
      (∃ path : Path (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) point),
        ∀ i, χ ((rebase path).symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1) ∧
      ∀ (A : PartialDiffeomorph (𝓡 2) annulusModel (surface (2*r)) Annulus ∞) (onto : A.target=univ)
        (k : LongArc) (s : Cutoff k) (T : FramedTube s),
        let c := TubeBlock.coordinates (F:=surface₀) A onto D fwd inv s
        let h := TubeBlock.aligned (F:=surface₀) A onto D fwd inv s
        ∀ (θ : Circle) (a : Path point (entry c s θ))
        (b : Path (exitPoint c s θ) (low (south n₀))),
        (∀ x, up x ∈ access c s) → (∀ x, low x ∈ access c s) →
        (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        Path.Homotopic (Horizontal.lambda n₀) (route c s θ a b) →
        let changeBase := rebase ((referencePath c s D h θ a).map (Cutoff.outsideIntoOld c s).continuous)
        χ (changeBase (Cutoff.oldMeridian c s)) = .ofAdd 1 →
        sourceSlope c s θ a = onLoops up (south n₀) (SeamLongitudes.main (2*r) (by omega)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc),
            χK (meridian s.normalCircle 1) = .ofAdd 1 →
            χK (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 1 →
            orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 0 →
            ∃ B : ProductTube (c.replaceMap k),
              ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
              ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
              Injective (onLoops (B.unitSection (ContinuousMap.const _ 1)) point) := by
  obtain ⟨D,χ,fwd,inv,mu,ready⟩ := OrientedEvenVertical.injective_from_main r hr p L arcs ss ts marks pos inf
  refine ⟨D,χ,fwd,inv,mu,?_⟩
  intro A onto k s T c h θ a b hu hv ha hb crossing e old core χK posK zeroK infK
  obtain ⟨B,faithful⟩ := ready c k s T h θ a b hu hv ha hb crossing old core χK posK zeroK infK
  obtain ⟨kf,ki⟩ := nextTube_smooth c s D T h fwd inv
  exact smooth_unit (c.replacement k) (nextTube c s D T h) B point kf ki faithful

end EmbeddedSurfaces.Geometry.Seed.OrientedEvenAnnuli
#print axioms EmbeddedSurfaces.Geometry.Seed.OrientedEvenAnnuli.injective_from_annulus
