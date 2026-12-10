import DiskPairRoot
import EmbeddedSurfaces.Geometry.SeedEvenFirstWord
import EmbeddedSurfaces.Geometry.SeedVerticalInitial

/-! A single smooth normalized preliminary tube on which every two distinct
signed page banks have a root-free product in the entire geometric exterior. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.DiskPairInitial
open VerticalInitial
open ProductMarking PageBoundary PageCover Horizontal Rim Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual Horizontal.base DiskWhiskers.base
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem move (f : C(X,Y)) (h : C(Y,Z)) {x : X} {p q : Y} {v : Z}
    (u : Arrow p (f x)) (a : Arrow q p) (b : Arrow v (h q))
    (path : Path v (h p)) (eqn : .mk path = b ▷ a.map h) (z : Loops X x) :
    rebase path (onLoops h p (mapBasedLoops f u z)) = mapBasedLoops h b (mapBasedLoops f (a ▷ u) z) := by
  apply toPathClass_injective
  change (Path.Homotopic.Quotient.mk path) ▷ (toPathClass (mapBasedLoops f u z)).map h ▷ (Path.Homotopic.Quotient.mk path).symm =
    b ▷ (toPathClass (mapBasedLoops f (a ▷ u) z)).map h ▷ b.symm
  rw [eqn]
  simp [toPathClass_mapBasedLoops,map_trans,map_rev,Path.Homotopic.Quotient.trans_assoc]

variable (g : ℕ) (hg : 0<g) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin g → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
local notation "n₀" => g
local notation "up" => Horizontal.upper n₀
local notation "low" => Horizontal.lower n₀
local notation "point" => up (south n₀)
local notation "q₀" => Horizontal.base p L arcs ss
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda n₀)
local notation "pre" => DiskHistory.preliminary p L arcs

include hg pos inf o v in
/-- At the upper page basepoint the two old restrictions agree, the upper
one is injective, and the transferred ambient character kills that group. -/
theorem smooth_root_pages :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) (D.unitSection (ContinuousMap.const _ 1) point) →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      χ (Boundary.meridian D.boundary point) = .ofAdd 1 ∧
      (∃ path : Path (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) point),
        ∀ i, χ ((rebase path).symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1) ∧
      lowerPush g p L arcs D = upperPush g p L arcs D ∧ Injective (upperPush g p L arcs D) ∧
        (∀ z, χ (upperPush g p L arcs D z) = 1) ∧
          ∀ (i j : Fin g), i≠j → FreeBoundary.RootFree
            (upperPush g p L arcs D (EvenFirstWord.pageLetter i false * EvenFirstWord.pageLetter j true)) := by
  obtain ⟨c,hmu,hj⟩ := SurfaceFactor.extend_characters p L arcs ss marks pos o v hg
  obtain ⟨radius,T₀,hR,rad,fwd,rev⟩ := NormalGerm.diffeomorphic_productTube_radial p L arcs ss ts
  let S := LongitudeSubgroups.normalized arcs ss ts marks
  obtain ⟨u,sm,based⟩ := SurfaceFactor.based_normal_smooth p L arcs ss S q₀ T₀
  let D := T₀.reframe u
  have aligned : ∃ b : Arrow (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) (q₀).val),
      mapBasedLoops (D.unitSection (ContinuousMap.const _ 1)) b = DiskPush.based p L arcs ss S q₀ := by
    unfold D
    rw [T₀.reframe_section]
    exact based
  obtain ⟨b,ρ⟩ := aligned
  obtain ⟨J,w,_,_,_⟩ := horizontal_restrictions p L arcs ss q₀ ts marks pos o v hg inf
  have hc := SurfaceFactor.calibrated p L arcs ss ts q₀ marks pos c hj
  let h := D.unitSection (ContinuousMap.const _ 1)
  let a : Arrow (q₀).val point := .mk (Horizontal.approach p L arcs ss q₀)
  let accessPath := Horizontal.approach p L arcs ss q₀
  let pathClass := b ▷ a.map h
  have rep : ∃ path : Path (DiskWhiskers.base p L arcs ss) (h point), .mk path = pathClass := by
    generalize pathClass = q
    induction q using Path.Homotopic.Quotient.ind with | mk path => exact ⟨path,rfl⟩
  obtain ⟨path,hpath⟩ := rep
  let e := rebase path
  have U (z : Loops (Page n₀) (south n₀)) : e (upperPush g p L arcs D z) =
      mapBasedLoops h b (fromUpper p L arcs ss q₀ z) := by
    have eqn := move up h (.refl point) a b path hpath z
    rw [Based.based_refl,Path.Homotopic.Quotient.trans_refl] at eqn
    exact eqn
  have V (z : Loops (Page n₀) (south n₀)) : e (lowerPush g p L arcs D z) =
      mapBasedLoops h b (fromLower p L arcs ss q₀ z) := move low h down a b path hpath z
  change mapBasedLoops h b = DiskPush.based p L arcs ss S q₀ at ρ
  simp only [ρ] at U V
  have signed (i : Fin g) : (c.comp e.toMonoidHom) (e.symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1 :=
    (congrArg c (e.apply_symm_apply _)).trans (hmu i)
  let i : Fin g := ⟨0,hg⟩
  have fiberPos : (c.comp e.toMonoidHom) (Boundary.meridian D.boundary point)=.ofAdd 1 :=
    (VerticalTail.initial_character p L arcs ss i o v ts T₀ u point hR rad c path).trans (hmu i)
  refine ⟨D,c.comp e.toMonoidHom,T₀.reframe_smooth fwd sm,T₀.reframe_inverse_smooth u rev sm,fiberPos,⟨path,signed⟩,MonoidHom.ext (fun z => e.injective ((V z).trans ((w z).2.trans ((w z).1.symm.trans (U z).symm)))),?_,?_,?_⟩
  · intro x y eqn
    apply J.injective
    apply Subtype.ext
    exact ((w x).1.symm.trans (U x).symm).trans ((congrArg e eqn).trans ((U y).trans (w y).1))
  · intro z
    exact (congrArg c (U z)).trans (DFunLike.congr_fun hc (fromUpper p L arcs ss q₀ z))

  · intro i j different
    have bank k : e (upperPush g p L arcs D (HorizontalBank.castGroup (HorizontalBank.rootSouth _) (PolygonTransport.generator k))) =
        LongitudeSubgroups.longitude p L arcs ss ts marks k := by
      rw [U]
      exact (SeamLongitudes.both_letters p L arcs ss ts marks q₀ k).1
    have word : e (upperPush g p L arcs D (EvenFirstWord.pageLetter i false * EvenFirstWord.pageLetter j true))=
        LongitudeSubgroups.longitude p L arcs ss ts marks i * (LongitudeSubgroups.longitude p L arcs ss ts marks j)⁻¹ := by
      simp only [EvenFirstWord.bank_value,Bool.false_eq_true,ite_false,ite_true,map_mul,map_inv,bank]
    have prim := GeometricDiskPairRoot.roof p L arcs ss ts marks pos o v different (inf i) (inf j)
    intro y n eqn
    exact prim (e y) n (((map_zpow e y n).symm.trans (congrArg e eqn)).trans word)
end EmbeddedSurfaces.Geometry.Seed.DiskPairInitial
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskPairInitial.smooth_root_pages
