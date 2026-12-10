import EmbeddedSurfaces.Geometry.RimVerticalMeridianPropagation
import Mathlib.Algebra.Group.Conj

/-! Actual conjugacy classes of the successor tube meridians and the marked edge meridian. -/
noncomputable section
open Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.MeridianClass
open RimIncidence NormalUpdate Cutoff RoofStep DisjointMeridian Amalgam

theorem map_class {A B : Type*} [Group A] [Group B] (f : A →* B) {x y : A}
    (h : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f g,by simpa only [map_mul,map_inv] using congrArg f hg⟩

private theorem free_class {X : Type} [TopologicalSpace X]
    {f g : C(Circle,X)} (H : f.Homotopy g) (b : Path (f 1) (g 1))
    : IsConj (rebase b (meridian g 1)) (meridian f 1) := by
  let a := H.evalAt 1
  let u := (winding (1:Circle)).symm (.ofAdd 1)
  have eqn := Based.homotopy H (1:Circle) (.mk (H.evalAt 1)) u
  simp only [Path.Homotopic.Quotient.trans_symm,Based.based_refl] at eqn
  have along : rebase a (meridian g 1)=meridian f 1 := eqn.symm
  let k := toLoop ((Path.Homotopic.Quotient.mk b) ▷ (Path.Homotopic.Quotient.mk a).symm)
  have conj : k * rebase a (meridian g 1) * k⁻¹ = rebase b (meridian g 1) := by
    apply toPathClass_injective
    simp [k,rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  exact (isConj_iff.mpr ⟨k,along ▸ conj⟩).symm

theorem commutes {S E : Type} [TopologicalSpace S] [TopologicalSpace E]
    (j : C(S × Circle,E)) (p : S) (z : Loops S p) : Commute (Boundary.sectionHom j p z) (Boundary.meridian j p) := by
  let sec := (ContinuousMap.id S).prodMk (ContinuousMap.const S (1:Circle))
  let fib := Boundary.fiber p
  let v := (winding (1:Circle)).symm (.ofAdd 1)
  have top : product p (1:Circle) (onLoops sec p z)=(z,1) := by
    obtain ⟨⟨x⟩⟩ := z
    induction x using Path.Homotopic.Quotient.ind with | mk x => rfl
  have mer (u : Loops Circle 1) : product p (1:Circle) (onLoops fib 1 u)=(1,u) := by
    obtain ⟨⟨x⟩⟩ := u
    induction x using Path.Homotopic.Quotient.ind with | mk x => rfl
  have comm : Commute (onLoops sec p z) (onLoops fib 1 v) := by
    apply (commute_map_iff (product p (1:Circle)).injective).mp
    rw [top,mer]
    exact Prod.commute_iff.mpr ⟨Commute.one_right _,Commute.one_left _⟩
  change Commute (onLoops (j.comp sec) p z) (onLoops (j.comp fib) 1 v)
  rw [onLoops_comp,onLoops_comp]
  exact comm.map (onLoops j (p,1))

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

/-- For any of the canonical successor tubes, its unit meridian is conjugate
in the marked group to the positive slice meridian in the product vertex.
The relation retains its sign independently of the two whiskers. -/
theorem successor : IsConj
    (normalMark c s D T h θ a hq (Boundary.meridian (nextTube c s D T h).boundary q))
    (right L R (meridian s.normalCircle 1,1)) := by
  let K := nextTube c s D T h
  let x := c.annulus.symm (1,s.d)
  let p : Path x q := ((PathConnectedSpace.somePath ((1:Circle),s.d) (1,0)).map (annulusSource c).continuous).trans (sourceReference c s θ a).symm
  let H : (K.boundary.comp (Boundary.fiber x)).Homotopy (K.boundary.comp (Boundary.fiber q)) :=
    { toFun := fun u => K.boundary (p u.1,u.2)
      continuous_toFun := K.boundary.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z => by simp [Boundary.fiber]
      map_one_left := fun z => by simp [Boundary.fiber] }
  let b := ((referencePath c s D h θ a).map (into (c.outside k s.radius)).continuous).symm
  let n := nextTrack c s D T h hq
  
  change IsConj (surgeryGroup c s (rebase b (atStart n _))) _
  rw [old_follow,←slice_value c s]
  change IsConj (surgeryGroup c s (rebase (b.trans n) (meridian (K.boundary.comp (Boundary.fiber q)) 1))) _
  exact map_class (surgeryGroup c s).toMonoidHom (free_class ((nextTube_oriented c s D T h).some.trans H) (b.trans n))

/-- The actual second edge's positive generator in the previous outer presentation. -/
theorem second : IsConj (secondVertex c s D T h θ a hq c₂ s₂ h₂ φ a₂ (oldMeridian c₂ s₂))
    (right L R (meridian s.normalCircle 1,1)) := by
  change IsConj (normalMark c s D T h θ a hq (oldMark c₂ s₂ (nextTube c s D T h) h₂ φ a₂ _)) _
  rw [VerticalMeridian.oldMark_meridian]
  exact successor c s D T h θ a hq

end EmbeddedSurfaces.Geometry.Rim.MeridianClass
#print axioms EmbeddedSurfaces.Geometry.Rim.MeridianClass.commutes
#print axioms EmbeddedSurfaces.Geometry.Rim.MeridianClass.successor
#print axioms EmbeddedSurfaces.Geometry.Rim.MeridianClass.second
#print axioms EmbeddedSurfaces.Geometry.Rim.MeridianClass.map_class
