import EmbeddedSurfaces.Geometry.RimMeridianClass
import EmbeddedSurfaces.Geometry.SeedEvenMeridianMark

/-! Based normal meridians across a framed crossing.  The comparison in the
exit fiber is kept separate from the change of basing at an arbitrary
point of the accessible lead. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open FramedTube RimIncidence Cutoff RoofStep Amalgam Seed.BasedDiskGroup

private theorem along_tracks {S E : Type} [TopologicalSpace S] [TopologicalSpace E]
    {f g : C(S,E)} (H : f.Homotopy g) {x y : S} (p : Path x y) :
    (.mk (H.evalAt x) : Arrow _ _) ▷ (.mk p : Arrow _ _).map g =
      (.mk p : Arrow _ _).map f ▷ .mk (H.evalAt y) :=
  ((FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (.mk p)).symm

private theorem based_path {E : Type} [TopologicalSpace E] {x y : E} (p : Path x y) (v : Loops E y) :
    toPathClass (rebase p v) = (.mk p : Arrow _ _) ▷ toPathClass v ▷ (.mk p : Arrow _ _).symm :=
  toPathClass_toLoop _

private theorem move_loop {E : Type} [TopologicalSpace E] {x y z : E} (b : Path x y)
    (l : Loops E x) {v' : Loops E z} {t : E} (u : Loops E t)
    (A : Path x z) (B : Path z t) (F : Path y t)
    (e : (.mk A : Arrow _ _) ▷ .mk B = toPathClass l ▷ .mk b ▷ .mk F)
    (p : rebase B u = v' ) : rebase A v' = l * rebase b (rebase F u) * l⁻¹ := by
  rw [←p]
  apply toPathClass_injective
  simp only [based_path,toPathClass_mul,toPathClass_inv]
  rw [show (.mk A : Arrow _ _) ▷ ((.mk B : Arrow _ _) ▷ toPathClass u ▷ (.mk B : Arrow _ _).symm) ▷ (.mk A : Arrow _ _).symm =
    ((.mk A : Arrow _ _) ▷ .mk B) ▷ toPathClass u ▷ ((.mk A : Arrow _ _) ▷ .mk B).symm from by
      simp [rev_trans,Path.Homotopic.Quotient.trans_assoc],e]
  simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
    (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "O" => oldInNew c s D h
local notation "K" => nextTube c s D T h
local notation "N" => sectionMap c s D T h
local notation "U" => (K).unitSection (ContinuousMap.const _ 1)
variable {q r : F.surface.carrier} (θ : Circle)
  (a : Path q (entry c s θ)) (b : Path (exitPoint c s θ) r)
  (hq : q∈access c s) (hr : r∈access c s)
  (ha : ∀t, a t ∈ access c s) (hb : ∀t,b t ∈ access c s)

include ha hb in
/-- The based meridian at either end of an actual crossing, with its own
canonical track. Their transport differs by conjugation by the inserted
longitude. -/
theorem crossing_fibers_of (B : ProductTube (c.replaceMap k))
    (H : (N).Homotopy (B.unitSection (.const _ 1))) :
    rebase ((switchPath c s D T h hq).trans (H.evalAt q)) (Boundary.meridian B.boundary q) =
    inserted c s D T h θ a * rebase ((route c s θ a b).map (O).continuous)
      (rebase ((switchPath c s D T h hr).trans (H.evalAt r)) (Boundary.meridian B.boundary r)) *
      (inserted c s D T h θ a)⁻¹ := by
  let p := route c s θ a b
  have path := vertical_path c s D T h θ a b hq hr ha hb
  have nat := along_tracks H p
  have step : (.mk ((switchPath c s D T h hq).trans (H.evalAt q)) : Arrow _ _) ▷ .mk (p.map (B.unitSection (.const _ 1)).continuous) =
      toPathClass (inserted c s D T h θ a) ▷ .mk (p.map (O).continuous) ▷ .mk ((switchPath c s D T h hr).trans (H.evalAt r)) := by
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_map]
    rw [Path.Homotopic.Quotient.trans_assoc, nat, ←Path.Homotopic.Quotient.trans_assoc,path]
    simp [p,Path.Homotopic.Quotient.trans_assoc]
  exact move_loop _ _ _ _ _ _ step (VerticalMeridian.fiber_transport B.boundary p)

include ha hb in
/-- The based meridian at either end of an actual crossing, with its own
canonical track. Their transport differs by conjugation by the inserted
longitude. -/
theorem crossing_fibers :
    rebase (nextTrack c s D T h hq) (Boundary.meridian (K).boundary q) =
    inserted c s D T h θ a * rebase ((route c s θ a b).map (O).continuous)
      (rebase (nextTrack c s D T h hr) (Boundary.meridian (K).boundary r)) *
      (inserted c s D T h θ a)⁻¹ :=
  crossing_fibers_of c s D T h θ a b hq hr ha hb _ (nextHomotopy c s D T h)

private theorem exit_access : exitPoint c s θ ∈ access c s := by
  intro _
  change s.d ≤ |(c.annulus (c.annulus.symm (θ,s.d))).2|
  have he : c.annulus (c.annulus.symm (θ,s.d))=(θ,s.d) := c.annulus.right_inv (c.annulus_target _)
  rw [he,abs_of_pos s.hd]

private theorem exit_base : O (exitPoint c s θ) = slice c θ (endCircle s 1) := by
  apply Subtype.ext
  exact h θ s.d 1 (by rw [abs_of_pos s.hd]; linarith) (by simp)

private def identify {E : Type} [TopologicalSpace E] {x y : E} (e : x=y) : Path x y :=
  (Path.refl x).cast rfl e.symm

/-- A based loop at the old parallel's positive exit in the new complement.
It traverses the true meridian of the straight end in the framed slice. -/
def exitMeridian : Loops _ (O (exitPoint c s θ)) :=
  rebase (identify (exit_base c s D h θ)) (onLoops (slice c θ) _ (meridian (endCircle s) 1))

private theorem cast_arrow {E : Type} [TopologicalSpace E] {x y z : E}
    (p : Path x y) (e : y=z) :
    (.mk p : Arrow x y) ▷ .mk (identify e) = .mk (p.cast rfl e.symm) := by
  subst z
  change _ ▷ .refl y = .mk p
  simp

private theorem to_exit :
    rebase ((route c s θ a (.refl _)).map (O).continuous) (exitMeridian c s D h θ) =
      mapBasedLoops (slice c θ) (.mk (exitWhisker c s D h θ a)) (meridian (endCircle s) 1) := by
  let p := (a.trans (crossing c s θ)).map (O).continuous
  let e := exit_base c s D h θ
  have arrow : (.mk ((route c s θ a (.refl _)).map (O).continuous) : Arrow _ _) ▷ .mk (identify e) =
      .mk (exitWhisker c s D h θ a) := by
    have same : (.mk ((route c s θ a (.refl _)).map (O).continuous) : Arrow _ _) = .mk p := by
      simp [p,route,Path.Homotopic.Quotient.mk_map]
    rw [same]; exact cast_arrow p e
  apply toPathClass_injective
  simp only [exitMeridian,based_path,toPathClass_mapBasedLoops]
  change _ ▷ ((.mk (identify e) : Arrow _ _) ▷ _ ▷ (.mk (identify e) : Arrow _ _).symm) ▷ _ = _
  rw [←arrow]; simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- The local comparison for the selected successor and section homotopy,
at a single point of the straight positive end. -/
def ExitFiberMatches : Prop :=
  rebase (nextTrack c s D T h (exit_access c s θ))
      (Boundary.meridian (K).boundary (exitPoint c s θ)) = exitMeridian c s D h θ

local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)

include ha in
/-- The signed based whisker at every accessible lead reduces to one
exit-fiber comparison. The longitude cancels by peripheral commutation. -/
theorem successor_iff_exit_of (B : ProductTube (c.replaceMap k))
    (H : (N).Homotopy (B.unitSection (.const _ 1))) :
    pushoutMark c s D h θ a (rebase ((switchPath c s D T h hq).trans (H.evalAt q)) (Boundary.meridian B.boundary q)) =
        right L R (meridian s.normalCircle 1,1) ↔
      rebase ((switchPath c s D T h (exit_access c s θ)).trans (H.evalAt (exitPoint c s θ)))
        (Boundary.meridian B.boundary (exitPoint c s θ)) = exitMeridian c s D h θ := by
  let r := exitPoint c s θ
  let hr := exit_access c s θ
  let p := (route c s θ a (.refl r)).map (O).continuous
  let l := inserted c s D T h θ a
  let M := pushoutMark c s D h θ a
  let m := exitMeridian c s D h θ
  let u := rebase ((switchPath c s D T h hr).trans (H.evalAt r)) (Boundary.meridian B.boundary r)
  have eqn : pushoutMark c s D h θ a (rebase ((switchPath c s D T h hq).trans (H.evalAt q)) (Boundary.meridian B.boundary q)) =
      M (l * rebase p u * l⁻¹) :=
    congrArg M (crossing_fibers_of c s D T h θ a (.refl r) hq hr ha (fun _ => hr) B H)
  have base : M (rebase p m) = right L R (meridian s.normalCircle 1,1) := by
    rw [show rebase p m = _ from to_exit c s D h θ a]
    exact ((common_presentation c s D h θ a).2 _).trans (by rw [toCenter_meridian])
  have lon : M l = right L R (toCenter s (T.constantLongitude 1),1) :=
    (common_presentation c s D h θ a).2 _
  have comm : Commute (M l) (M (rebase p m)) := by
    rw [lon,base]
    exact (Prod.commute_iff.mpr ⟨Seed.EvenMeridianMark.leaf_commutes s T,Commute.one_right _⟩).map (right L R)
  have fixed : M (l * rebase p m * l⁻¹) = M (rebase p m) := by
    rw [map_mul,map_mul,map_inv,comm.eq]; group
  rw [eqn,←base,←fixed,M.injective.eq_iff,mul_left_inj,mul_right_inj,(rebase p).injective.eq_iff]

include ha in
/-- The signed based whisker at every accessible lead reduces to one
exit-fiber comparison. The longitude cancels by peripheral commutation. -/
theorem successor_iff_exit :
    normalMark c s D T h θ a hq (Boundary.meridian (K).boundary q) =
        right L R (meridian s.normalCircle 1,1) ↔ ExitFiberMatches c s D T h θ :=
  successor_iff_exit_of c s D T h θ a hq ha _ (nextHomotopy c s D T h)

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.crossing_fibers
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.successor_iff_exit
