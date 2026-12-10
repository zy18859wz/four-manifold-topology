import EmbeddedSurfaces.Geometry.RimVerticalMeridian
import EmbeddedSurfaces.Geometry.RimVerticalMeridianChoice

/-! Signed meridians in the second van Kampen torus, with the actual first
replacement tube and all intermediate path changes of the two-stage seed. -/
noncomputable section
open Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
open RimIncidence NormalUpdate Cutoff RoofStep DisjointMeridian Amalgam

theorem free_value {X : Type} [TopologicalSpace X] {B : Type*} [CommGroup B]
    {f g : C(Circle,X)} (H : f.Homotopy g) (b : Path (f 1) (g 1))
    (ψ : Loops X (f 1) →* B) :
    ψ (rebase b (meridian g 1)) = ψ (meridian f 1) := by
  let a := H.evalAt 1
  let u := (winding (1:Circle)).symm (.ofAdd 1)
  have eqn := Based.homotopy H (1:Circle) (.mk (H.evalAt 1)) u
  simp only [Path.Homotopic.Quotient.trans_symm,Based.based_refl] at eqn
  have along : rebase a (meridian g 1)=meridian f 1 := eqn.symm
  let k := toLoop ((Path.Homotopic.Quotient.mk b) ▷ (Path.Homotopic.Quotient.mk a).symm)
  have conj : k * rebase a (meridian g 1) * k⁻¹ = rebase b (meridian g 1) := by
    apply toPathClass_injective
    simp [k,rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  simpa only [map_mul,map_inv,mul_inv_cancel_comm,along] using congrArg ψ conj.symm

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc}
    (s : Cutoff k) (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
    {q : F.surface.carrier} (θ : Circle) (a : Path q (entry c s θ)) (hq : q ∈ access c s)
    (c₂ : Coordinates (c.replacement k)) {k₂ : LongArc} (s₂ : Cutoff k₂)
    (h₂ : Aligned c₂ s₂ (nextTube c s D T h)) (φ : Circle)
    (a₂ : Path q (entry (F:=c.replacement k) c₂ s₂ φ))
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected _ _
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

private theorem slice_value :
    surgeryGroup c s (meridian ((includeSlice (k:=k) c).comp s.normalCircle) 1) =
      right L R (meridian s.normalCircle 1,1) := by
  change geometricPushout c s (onLoops ((includeSlice (k:=k) c).comp s.normalCircle) 1 _) = _
  rw [onLoops_comp,includeSlice_eq]
  unfold geometricPushout fromKnot
  rw [TwoOpen.presentation_fromV,MulEquiv.apply_symm_apply]
  rfl

/-- In the based marking of the canonical successor tube, its fiber has
the same abelian character as the positively oriented knot meridian. -/
theorem successor_fiber {B : Type*} [CommGroup B] (ψ : GroupPushout L R →* B) :
    ψ (normalMark c s D T h θ a hq (Boundary.meridian (nextTube c s D T h).boundary q)) =
      ψ (right L R (meridian s.normalCircle 1,1)) := by
  let K := nextTube c s D T h
  let x := c.annulus.symm (1,s.d)
  let p : Path x q := ((PathConnectedSpace.somePath ((1:Circle),s.d) (1,0)).map (annulusSource c).continuous).trans (sourceReference c s θ a).symm
  let H : (K.boundary.comp (Boundary.fiber x)).Homotopy (K.boundary.comp (Boundary.fiber q)) :=
    { toFun := fun u => K.boundary (p u.1,u.2)
      continuous_toFun := K.boundary.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z => by simp [Boundary.fiber]
      map_one_left := fun z => by simp [Boundary.fiber] }
  let ν := ψ.comp (surgeryGroup c s).toMonoidHom
  let b := ((referencePath c s D h θ a).map (into (c.outside k s.radius)).continuous).symm
  let n := nextTrack c s D T h hq
  
  change ν (rebase b (atStart n _))=_
  rw [old_follow]
  exact (free_value ((nextTube_oriented c s D T h).some.trans H) (b.trans n) ν).trans
    (congrArg ψ (slice_value c s))

/-- For every character, the true second signed meridian has the same
value as the positive meridian of the first knot. There is no hypothesis
on the slope, chart placement, or the restriction to the old vertex. -/
theorem second_character {B : Type*} [CommGroup B] (ψ : GroupPushout L R →* B) :
    ψ (secondVertex c s D T h θ a hq c₂ s₂ h₂ φ a₂ (oldMeridian c₂ s₂)) =
      ψ (right L R (meridian s.normalCircle 1,1)) := by
  change ψ (normalMark c s D T h θ a hq (oldMark c₂ s₂ (nextTube c s D T h) h₂ φ a₂ _))=_
  rw [oldMark_meridian]
  exact successor_fiber c s D T h θ a hq ψ

theorem second_positive (χK : Loops _ (s.normalCircle 1) →* Zc)
    (positive : χK (meridian s.normalCircle 1) = .ofAdd 1)
    (ψ : GroupPushout L R →* Zc) (onKnot : ∀ y, ψ (right L R y)=χK y.1) :
    ψ (secondVertex c s D T h θ a hq c₂ s₂ h₂ φ a₂ (oldMeridian c₂ s₂))=.ofAdd 1 :=
  (second_character c s D T h θ a hq c₂ s₂ h₂ φ a₂ ψ).trans ((onKnot _).trans positive)

end EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.second_character
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.second_positive

#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.successor_fiber
