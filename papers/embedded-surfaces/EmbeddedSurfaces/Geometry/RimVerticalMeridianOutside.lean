import EmbeddedSurfaces.Geometry.RimVerticalMeridian

/-! Preservation of the signed meridian of a disjoint second seam. The
circle and both basing paths are mapped through the common outside. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 850000
namespace EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
open RimIncidence NormalUpdate Cutoff RoofStep DisjointMeridian Amalgam

private theorem independent {X : Type*} [TopologicalSpace X] {x y : X}
    {B : Type*} [CommGroup B] (χ : Loops X x →* B) (a b : Path x y) (m : Loops X y) :
    χ (rebase a m) = χ (rebase b m) := by
  let g := toLoop ((Path.Homotopic.Quotient.mk b) ▷ (Path.Homotopic.Quotient.mk a).symm)
  have e : g * rebase a m * g⁻¹ = rebase b m := by
    apply toPathClass_injective
    simp [g,rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  simpa only [map_mul,map_inv,mul_inv_cancel_comm] using congrArg χ e

private theorem change_circle {X : Type} [TopologicalSpace X] {x : X}
    {B : Type*} [CommGroup B] (χ : Loops X x →* B) (f g : C(Circle,X))
    (a : Path x (f 1)) (b : Path x (g 1)) (eqn : ∀ z, f z=g z) :
    χ (rebase a (meridian f 1)) = χ (rebase b (meridian g 1)) := by
  obtain rfl : f=g := ContinuousMap.ext eqn
  exact independent χ a b _

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c j : Coordinates F)
    {k k₂ : LongArc} (s : Cutoff k) (s₂ : Cutoff k₂)
    (disj : Disjoint j.block.target c.block.target)

include disj in
private theorem sep {x : F.surface.carrier} (hx : x ∈ j.annulus.source) :
    x ∉ c.annulus.source := by
  rw [← j.preimage_block] at hx
  rw [← c.preimage_block]
  exact Set.disjoint_left.mp disj hx

/-- The very same chart for the unused seam is a smooth chart of the new
embedded pair, including the assertion that no other sheet meets the block. -/
def remaining : Coordinates (c.replacement k) where
  annulus := j.annulus
  annulus_onto := j.annulus_onto
  block := j.block
  block_full := j.block_full
  preimage_block := by
    ext x
    change c.replaceMap k x ∈ j.block.target ↔ x ∈ j.annulus.source
    by_cases hx : x ∈ c.annulus.source
    · have hj : x ∉ j.annulus.source := fun h => sep c j disj h hx
      have hnew : c.replaceMap k x ∈ c.block.target := by
        exact (c.preimage_after k ▸ hx : x ∈ (c.replaceMap k) ⁻¹' c.block.target)
      exact iff_of_false (fun h => Set.disjoint_left.mp disj h hnew) hj
    · rw [c.replace_off k hx]
      exact Set.ext_iff.mp j.preimage_block x
  on_annulus := fun x hx => (c.replace_off k (sep c j disj hx)).trans (j.on_annulus x hx)

local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected _ _
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "newι" => into (c.outside k s.radius)
local notation "oldι" => outsideIntoOld c s
local notation "C" => outsideCircle c j s s₂ disj

/-- No null-slope hypothesis is needed to transport the second positively
oriented circle through the *full torus* amalgamation. -/
theorem surgeryGroup_outside_meridian (b : Path (s.star c).center (C 1)) :
    surgeryGroup c s (atStart (b.map (newι).continuous) (meridian ((newι).comp C) 1)) =
      left L R (atStart (b.map (oldι).continuous) (oldMeridian j s₂)) := by
  let w := atStart b (meridian C 1)
  have h : surgeryGroup c s ((s.star c).fromU w) = left L R (outsideOldEquiv c s w) :=
    TwoOpen.presentation_fromU (s.star c) L R (outsideOldEquiv c s) (s.sideCoords c)
      (s.edgeCoords c) (old_incidence c s) (s.new_incidence c) w
  exact (congrArg (surgeryGroup c s) (new_transport c j s s₂ disj b).symm).trans
    (h.trans (congrArg (left L R) (old_transport c j s s₂ disj b)))

variable (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
    {q : F.surface.carrier} (θ : Circle) (a : Path q (entry c s θ)) (hq : q ∈ access c s)
    (c₂ : Coordinates (c.replacement k)) (h₂ : Aligned c₂ s₂ (nextTube c s D T h))
    (φ : Circle) (a₂ : Path q (entry (F:=c.replacement k) c₂ s₂ φ))

include disj in
/-- Every abelian character extending the old character gives the second
circle its original signed value. Only the parametrized circle must agree
in the common outside. The other two chart maps need not agree globally. -/
theorem second_value
    (hj : Aligned j s₂ D) (b : Path q (entry j s₂ φ))
    (shared : ∀ z : Circle, c₂.block (1,0,s₂.d • (z:ℂ)) = j.block (1,0,s₂.d • (z:ℂ)))
    {B : Type*} [CommGroup B]
    (χ : Loops _ (D.unitSection (ContinuousMap.const _ 1) q) →* B)
    (ψ : GroupPushout L R →* B)
    (extendsOld : ∀ x, ψ (left L R x)=χ (oldMark c s D h θ a x)) :
    ψ (secondVertex c s D T h θ a hq c₂ s₂ h₂ φ a₂ (oldMeridian c₂ s₂)) =
      χ (Boundary.meridian D.boundary q) := by
  let P := referencePath c s D h θ a
  let Q := referencePath c₂ s₂ (nextTube c s D T h) h₂ φ a₂
  let N := nextTrack c s D T h hq
  let A := (P.map (newι).continuous).symm
  let B₂ := Q.map (outsideIntoOld c₂ s₂).continuous
  let conn := connector c j s s₂ disj
  let ν := ψ.comp (surgeryGroup c s).toMonoidHom
  change ν (rebase A (rebase N (rebase B₂ _))) = _
  rw [←oldCircle_signed]
  change ν (rebase A (atStart N (atStart B₂ _))) = _
  rw [old_follow]
  change ν (rebase (A.trans N) (atStart B₂ _)) = _
  rw [old_follow]
  calc
    _ = ν (atStart (conn.map (newι).continuous) (meridian ((newι).comp C) 1)) :=
      change_circle ν (oldCircle c₂ s₂) ((newι).comp C) ((A.trans N).trans B₂) (conn.map (newι).continuous) (fun z => Subtype.ext (shared z))
    _ = ψ (left L R (atStart (conn.map (oldι).continuous) (oldMeridian j s₂))) :=
      congrArg ψ (surgeryGroup_outside_meridian c j s s₂ disj conn)
    _ = χ (oldMark c s D h θ a (atStart (conn.map (oldι).continuous) (oldMeridian j s₂))) :=
      extendsOld _
    _ = χ (oldMark j s₂ D hj φ b (oldMeridian j s₂)) := by
      change χ (rebase (P.map (oldι).continuous) (atStart _ _)) = _
      rw [old_follow]
      exact independent χ _ _ _
    _ = _ := congrArg χ (oldMark_meridian j s₂ D hj φ b)

end EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.remaining
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.surgeryGroup_outside_meridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.second_value
