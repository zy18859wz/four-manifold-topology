import EmbeddedSurfaces.Algebra.ConjugatedDouble
import EmbeddedSurfaces.Geometry.RimBothFactors
import EmbeddedSurfaces.Geometry.SeedPageVertexMaps

/-! Based geometric vertex formulas on the actual even parameter surface
after a vertical replacement of the preliminary embedding. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.EvenVertical
open ProductMarking PageBoundary PageCover Horizontal Amalgam Rim Rim.NormalUpdate Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ) (hr : 0<r)
local notation "n₀" => 2*r
local notation "P" => evenRegions r hr
local notation "point" => Horizontal.upper n₀ (south n₀)
local notation "C₀" => (peripheral P ()).range

/-- The actual surface based on the upper page, marked by its double
along the image of the actual boundary subgroup. -/
def basedDouble : Loops (surface n₀) point ≃* DoubleEmbedding.Double C₀ :=
  (physical P (.refl point)).symm.trans ((groupEquiv P).symm.trans (evenRangeDouble r hr))

private theorem vertex_upper (x : Loops (Page n₀) (south n₀)) :
    (basedDouble r hr).symm (left (C₀).subtype (C₀).subtype x) = onLoops (Horizontal.upper n₀) (south n₀) x := by
  let v := (vertex (g:=n₀) true).symm x
  have e := even_upper r hr v
  have a : evenRangeDouble r hr ((groupEquiv P).symm ((cover P).fromU v)) = left (C₀).subtype (C₀).subtype x := by
    change DoubleEmbedding.rangeDouble _ (evenDouble r hr _) = _
    rw [e, DoubleEmbedding.rangeDouble_left,MulEquiv.apply_symm_apply]
  rw [←a]
  change physical P (.refl point) ((groupEquiv P) ((evenRangeDouble r hr).symm ((evenRangeDouble r hr) _)))=_
  rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply, physical_upper,Based.based_refl]

private theorem vertex_lower (x : Loops (Page n₀) (south n₀)) :
    (basedDouble r hr).symm (right (C₀).subtype (C₀).subtype x) =
      mapBasedLoops (Horizontal.lower n₀) (.mk (Horizontal.lambda n₀)) x := by
  let v := (vertex (g:=n₀) false).symm x
  have e := even_lower r hr v
  have a : evenRangeDouble r hr ((groupEquiv P).symm ((cover P).fromV () v)) = right (C₀).subtype (C₀).subtype x := by
    change DoubleEmbedding.rangeDouble _ (evenDouble r hr _) = _
    rw [e, DoubleEmbedding.rangeDouble_right,MulEquiv.apply_symm_apply]
  rw [←a]
  change physical P (.refl point) ((groupEquiv P) ((evenRangeDouble r hr).symm ((evenRangeDouble r hr) _)))=_
  have hp : ((P).point (P).preferred).val = south n₀ := even_preferred_point r hr
  rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply,physical_lower _ _ hp,Path.Homotopic.Quotient.refl_trans]

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r) → LongArc)
variable (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4))
abbrev preliminarySurface := DiskHistory.oriented p L arcs o v (List.finRange (2*r)) (List.nodup_finRange (2*r))
variable (c : Coordinates (preliminarySurface r p L arcs o v)) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube (preliminarySurface r p L arcs o v).parametrization)
variable (T : FramedTube s) (h : Aligned c s D)
variable (θ : Circle) (a : Path (Horizontal.upper (2*r) (south (2*r))) (entry c s θ))
local notation "topPage" => Horizontal.upper n₀
local notation "bottomPage" => Horizontal.lower n₀
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "newS" => sectionMap c s D T h
local notation "ref" => referencePath c s D h θ a
local notation "newι" => into (c.outside k s.radius)
local notation "oldι" => Cutoff.outsideIntoOld c s
local notation "eNew" => (rebase ((ref).map (newι).continuous)).symm.trans (Cutoff.surgeryGroup c s)
local notation "m" => Cutoff.oldEdge c s
local notation "n" => RimSurgery.knotEdge (meridian s.normalCircle 1)

/-- The old whole-surface section based at the very reference point of the torus edge. -/
def former : Loops (surface n₀) point →* Cutoff.OldGroup c s := (rebase ((ref).map (oldι).continuous)).symm.toMonoidHom.comp (onLoops oldS point)

variable (hu : ∀ x, Horizontal.upper (2*r) x ∈ access c s)
variable (hv : ∀ x, Horizontal.lower (2*r) x ∈ access c s)
local notation "sw" => Path.Homotopic.Quotient.mk (switchPath c s D T h (hu (south n₀)))

/-- The actual new section in the based double and based rim-pushout coordinates. -/
def updated : DoubleEmbedding.Double C₀ →* GroupPushout m n := (eNew).toMonoidHom.comp ((mapBasedLoops newS sw).comp (basedDouble r hr).symm.toMonoidHom)

local notation "prior" => former r p L arcs o v c s D h θ a
local notation "after₀" => updated r hr p L arcs o v c s D T h θ a hu
local notation "oldTop" => (prior).comp (onLoops topPage (south n₀))
local notation "oldBottom" => (prior).comp (mapBasedLoops bottomPage (.mk (Horizontal.lambda n₀)))
local notation "positiveLongitude" => BasedDiskGroup.toCenter s (T.constantLongitude 1)
variable (b : Path (exitPoint c s θ) (Horizontal.lower (2*r) (south (2*r))))
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
variable (across : Path.Homotopic (Horizontal.lambda (2*r)) (route c s θ a b))

private theorem mapped_on {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (j : C(Y,Z)) {x : X} {q : Z} (w : Arrow q (j (f x))) (z : Loops X x) :
    mapBasedLoops j w (onLoops f x z) = mapBasedLoops (j.comp f) w z := by
  rw [←Based.based_refl,Based.compose]; simp

include hv ha hb across in
/-- Evaluation on both copies of the actual page group, including the
literal signed product-vertex conjugation in the same presentation. -/
theorem both_vertices (z : Loops (Page n₀) (south n₀)) :
    after₀ (left (C₀).subtype (C₀).subtype z) = left m n (oldTop z) ∧
      after₀ (right (C₀).subtype (C₀).subtype z) =
        MulAut.conj (right m n (positiveLongitude,1)) (left m n (oldBottom z)) := by
  let downPath := Path.Homotopic.Quotient.mk (Horizontal.lambda n₀)
  let R := Path.Homotopic.Quotient.mk (route c s θ a b)
  have pathEq : downPath = R := Quotient.sound across
  obtain ⟨old,knot⟩ := common_presentation c s D h θ a
  obtain ⟨u,v₁⟩ := pages_old_group c s D T h topPage bottomPage hu hv (south n₀) (south n₀) θ a b ha hb
  constructor
  · change eNew (mapBasedLoops newS sw ((basedDouble r hr).symm _)) = left m n _
    rw [vertex_upper]
    refine (congrArg eNew ((mapped_on topPage newS sw z).trans (u z))).trans ((old _).trans ?_)
    apply congrArg (left m n)
    change (rebase ((ref).map (oldι).continuous)).symm (onLoops ((oldS).comp topPage) _ z) =
      (rebase ((ref).map (oldι).continuous)).symm (onLoops oldS point (onLoops topPage _ z))
    rw [onLoops_comp]
    rfl
  · change eNew (mapBasedLoops newS sw ((basedDouble r hr).symm _)) = _
    rw [vertex_lower,Based.compose]
    change eNew (mapBasedLoops ((newS).comp bottomPage) (sw ▷ downPath.map newS) z) = _
    rw [pathEq]
    refine (congrArg eNew (v₁ z)).trans ?_
    have el : eNew (inserted c s D T h θ a) = right m n (positiveLongitude,1) := knot _
    have ey := old (mapBasedLoops ((oldS).comp bottomPage) (R.map oldS) z)
    rw [map_mul,map_mul,map_inv,el,MulAut.conj_apply]
    let t := right m n (positiveLongitude,1)
    apply congrArg (fun x => t*x*t⁻¹)
    refine ey.trans (congrArg (left m n) (congrArg (rebase ((ref).map (oldι).continuous)).symm ?_))
    have e := Based.compose bottomPage oldS downPath (.refl ((oldS) point)) z
    simp only [Path.Homotopic.Quotient.refl_trans] at e
    exact ((congrArg (fun v => mapBasedLoops ((oldS).comp bottomPage) (v.map oldS) z) pathEq).symm).trans (e.symm.trans (Based.based_refl oldS point _))

variable (γ : Zc ≃* (peripheral (evenRegions r hr) ()).range) (χ : Cutoff.OldGroup c s →* Zc)
variable (χK : Loops _ (s.normalCircle 1) →* Zc)

include hu hv ha hb across in
/-- A local criterion for faithfulness of the new push-off on the whole
physical even surface. All page restrictions in the hypotheses concern
the section of the old embedding. The two slope comparisons use the
signed meridian and the geometric perimeter subgroup. -/
theorem section_injective
    (same : oldBottom = oldTop) (faithful : Injective oldTop) (oldNull : ∀ z, χ (oldTop z)=1)
    (oldPositive : χ (Cutoff.oldMeridian c s) = .ofAdd 1)
    (slope : Cutoff.oldSlope c s = oldTop (γ (.ofAdd 1) : Loops (Page n₀) (south n₀)))
    (positive : χK (meridian s.normalCircle 1) = .ofAdd 1)
    (zero : χK positiveLongitude = 1) (infinite : orderOf positiveLongitude = 0) :
    Injective (onLoops newS point) := by
  let M : Alexander.Marking (Loops _ (s.normalCircle 1)) := ⟨χK,meridian s.normalCircle 1,positive⟩
  have seam (z : Zc) : m (1,z) = oldTop (γ z : Loops (Page n₀) (south n₀)) := by
    rw [Cutoff.old_edge_powers]
    change (Cutoff.oldMeridian c s) ^ (0:ℤ) * (Cutoff.oldSlope c s) ^ z.toAdd = _
    rw [zpow_zero,one_mul,slope]
    refine (map_zpow oldTop _ z.toAdd).symm.trans ?_
    exact congrArg oldTop (congrArg Subtype.val (MonoidHom.apply_mint _ γ.toMonoidHom z).symm)
  have detect (z : Zc × Zc) : χ (m z) = z.1 := by
    rw [Cutoff.old_edge_powers,map_mul,map_zpow,map_zpow,oldPositive,slope,oldNull,one_zpow,mul_one]
    exact (MonoidHom.apply_mint Zc (MonoidHom.id Zc) z.1).symm
  have hNew : Injective after₀ := by
    apply ConjugatedDouble.injective m M oldTop C₀ γ positiveLongitude seam χ detect oldNull faithful zero infinite
    · intro x; exact (both_vertices r hr p L arcs o v c s D T h θ a hu hv b ha hb across x).1
    · intro x
      have eq := (both_vertices r hr p L arcs o v c s D T h θ a hu hv b ha hb across x).2
      rw [same] at eq
      exact eq
  have basedInject : Injective (mapBasedLoops newS sw) := by
    intro x y eqn
    apply (basedDouble r hr).injective
    apply hNew
    change eNew (mapBasedLoops newS sw ((basedDouble r hr).symm _)) =
      eNew (mapBasedLoops newS sw ((basedDouble r hr).symm _))
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,eqn]
  intro x y eqn
  apply basedInject
  exact congrArg (rebase (switchPath c s D T h (hu (south n₀)))) eqn

include hu hv ha hb across in
/-- The injective section is realized as a constant unit normal section
of a product tubular neighborhood of the new embedded surface. -/
theorem normal_injective
    (same : oldBottom = oldTop) (faithful : Injective oldTop) (oldNull : ∀ z, χ (oldTop z)=1)
    (oldPositive : χ (Cutoff.oldMeridian c s) = .ofAdd 1)
    (slope : Cutoff.oldSlope c s = oldTop (γ (.ofAdd 1) : Loops (Page n₀) (south n₀)))
    (positive : χK (meridian s.normalCircle 1) = .ofAdd 1)
    (zero : χK positiveLongitude = 1) (infinite : orderOf positiveLongitude = 0) :
    ∃ B : ProductTube (c.replaceMap k), Injective (onLoops (B.unitSection (ContinuousMap.const _ 1)) point) := by
  have inj := section_injective r hr p L arcs o v c s D T h θ a hu hv b ha hb across γ χ χK same faithful
    oldNull oldPositive slope positive zero infinite
  obtain ⟨w,⟨H⟩⟩ := NormalUpdate.normal c s D T h
  refine ⟨(productTube c s D T h).reframe w,?_⟩
  rw [ProductTube.reframe_section]
  intro x y hxy
  apply inj
  let b₀ := Path.Homotopic.Quotient.mk (H.evalAt point)
  have e (z : Loops (surface n₀) point) :
      onLoops newS point z = mapBasedLoops _ b₀ z := by
    have eqn := Based.homotopy H point b₀ z
    rw [Path.Homotopic.Quotient.trans_symm] at eqn
    exact (Based.based_refl newS point z).symm.trans eqn
  exact (e x).trans ((congrArg (rebase (H.evalAt point)) hxy).trans (e y).symm)

/-- The marked page factors are the literal upper inclusion and the lower
inclusion based through the southern height fiber. -/
theorem base_upper (x : Loops (Page n₀) (south n₀)) :
    (basedDouble r hr).symm (left (C₀).subtype (C₀).subtype x)=onLoops (Horizontal.upper n₀) (south n₀) x :=
  vertex_upper r hr x

theorem base_lower (x : Loops (Page n₀) (south n₀)) :
    (basedDouble r hr).symm (right (C₀).subtype (C₀).subtype x)=
      mapBasedLoops (Horizontal.lower n₀) (.mk (Horizontal.lambda n₀)) x :=
  vertex_lower r hr x

end EmbeddedSurfaces.Geometry.Seed.EvenVertical
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenVertical.both_vertices
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenVertical.section_injective
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenVertical.normal_injective
