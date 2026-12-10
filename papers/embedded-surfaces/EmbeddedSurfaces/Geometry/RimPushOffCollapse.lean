import EmbeddedSurfaces.Geometry.RimAnnularDescent
import EmbeddedSurfaces.Geometry.RimVerticalMeridianPropagation

/-! The marked collapse commutes with the entire normal push-off of an
actual smooth rim replacement. The proof uses the single-crossing
longitude formula and transport descent over the two banks. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open RimIncidence Cutoff RoofStep Amalgam Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)
  {k : LongArc} (s : Cutoff k) (D : ProductTube F.parametrization) (T : FramedTube s)
  (h : Aligned c s D)
local notation "S" => F.surface.carrier
local notation "E" => OpenComplement (c.replaceMap k)
local notation "O" => oldInNew c s D h
local notation "N" => sectionMap c s D T h
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "newS" => (nextTube c s D T h).unitSection (ContinuousMap.const _ 1)
local notation "μ" => meridian s.normalCircle 1
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge μ
local instance : PathConnectedSpace E := surfaceComplement_pathConnected (c.replacement k)
variable {q : F.surface.carrier} (a : Path q (entry c s 1)) (hq : q ∈ access c s)
    (ha : ∀ t, a t ∈ access c s)
variable (e : Group.Abelianization (Loops _ (s.normalCircle 1)) ≃* Zc)
    (pos : e (Group.Abelianization.of (meridian s.normalCircle 1)) = .ofAdd 1)
    (null : e (Group.Abelianization.of (toCenter s (T.constantLongitude 1)))=1)

private theorem switch_trivial {G : Type*} [Group G] (τ : Transport E G)
    {x : S} (hx : x ∈ access c s) : τ.path (switchPath c s D T h hx)=1 :=
  (τ.path_congr (p:=switchPath c s D T h hx) (q:=Path.refl (O x)) (fun _ => rfl)).trans (τ.path_refl _)

theorem entry_access : entry c s 1 ∈ access c s := by
  intro _
  exact (show s.d ≤ |(-s.d)| by rw [abs_neg,abs_of_pos s.hd]).trans_eq
    (congrArg (fun b : Annulus => |b.2|) (c.annulus.right_inv (c.annulus_target (1,-s.d)))).symm

private theorem exit_access : exitPoint c s 1 ∈ access c s := by
  intro _
  exact (le_abs_self s.d).trans_eq
    (congrArg (fun b : Annulus => |b.2|) (c.annulus.right_inv (c.annulus_target (1,s.d)))).symm

/-- A homomorphism between the two actual, section-based exterior groups.
Both endpoint changes are those of the geometric van Kampen marking. -/
def sectionCollapse : Loops E ((newS) q) →* Loops _ ((oldS) q) :=
  (oldMark c s D h 1 a).toMonoidHom.comp ((RimSurgery.collapse L μ e pos).comp
    (normalMark c s D T h 1 a hq).toMonoidHom)

include ha null in
/-- Collapsing the knot vertex recovers the former push-off on every
surface loop, including loops with arbitrarily many annular crossings. -/
theorem sectionCollapse_push (w : Loops S q) :
    sectionCollapse c s D T h a hq e pos (onLoops (newS) q w) = onLoops (oldS) q w := by
  let r := RimSurgery.collapse L μ e pos
  let m := pushoutMark c s D h 1 a
  let f := r.comp m.toMonoidHom
  let τ := Transport.ofLoops f
  have eval (v : Loops E (O q)) : τ.val (toPathClass v)=f v := DFunLike.congr_fun (Transport.loops_ofLoops f) v
  have outside {x y : S} (p : Path x y) (inA : ∀ t, p t ∈ access c s) :
      (τ.pull N).path p = (τ.pull O).path p :=
    τ.path_congr (fun t => outside_section c s D T h (inA t))
  have dead : τ.val (toPathClass (inserted c s D T h 1 a))=1 := by
    rw [eval]
    change r (m (inserted c s D T h 1 a))=1
    have v := (common_presentation c s D h 1 a).2 (T.constantLongitude 1)
    change m (inserted c s D T h 1 a)=_ at v
    rw [v,RimSurgery.collapse_knot,null]; simp
  let b := Path.refl (exitPoint c s 1)
  have hex := exit_access c s
  have ins := congrArg (fun z : Arrow (O q) (N (exitPoint c s 1)) => τ.val z)
    (vertical_path c s D T h 1 a b hq hex ha (fun _ => hex))
  simp only [Transport.val_trans,dead,one_mul] at ins
  change τ.path (switchPath c s D T h hq) * (τ.pull N).path (route c s 1 a b) =
    (τ.pull O).path (route c s 1 a b) * τ.path (switchPath c s D T h hex) at ins
  rw [switch_trivial,switch_trivial,one_mul,mul_one] at ins
  simp only [route,Transport.path_trans,b,Transport.path_refl,mul_one,outside a ha] at ins
  have all := annular_descent c s (τ.pull N) (τ.pull O) (fun p hp => outside p hp) (mul_left_cancel ins) hq
  have base := congrArg (fun t : Loops S q →* _ => t w) all
  change τ.val ((toPathClass w).map N)=τ.val ((toPathClass w).map O) at base
  have cmp : f (mapBasedLoops N (.mk (switchPath c s D T h hq)) w)= f (onLoops O q w) := by
    rw [←eval,←eval,toPathClass_mapBasedLoops,Transport.val_trans,Transport.val_trans,Transport.val_symm]
    change τ.path _ * (τ.val _ * (τ.path _)⁻¹) = τ.val _
    rw [switch_trivial,one_mul,inv_one,mul_one,base]; rfl
  have old := old_push c s D h (ContinuousMap.id S) (.refl (oldOutside c s D h q)) w
  change oldFactor c s _ (mapBasedLoops (oldS) (.refl ((oldS) q)) w) = mapBasedLoops O (.refl (O q)) w at old
  rw [Based.based_refl,Based.based_refl] at old
  have vertex := (common_presentation c s D h 1 a).1 (onLoops (oldS) q w)
  change m (oldFactor c s _ (onLoops (oldS) q w)) = left L R ((oldMark c s D h 1 a).symm _) at vertex
  change oldFactor c s _ (onLoops (oldS) q w) = onLoops O q w at old
  change (oldMark c s D h 1 a) (f (rebase (nextTrack c s D T h hq) _))=_
  rw [next_basing,cmp,←old]
  change (oldMark c s D h 1 a) (r (m _))=_
  rw [vertex,RimSurgery.collapse_old,MulEquiv.apply_symm_apply]

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.sectionCollapse
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.sectionCollapse_push
