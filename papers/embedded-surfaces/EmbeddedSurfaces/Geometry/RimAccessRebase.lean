import EmbeddedSurfaces.Geometry.RimCoherentHistory

/-! Prepend a path from a common surface basepoint to the chosen surgery
bank.  Its old section, its new section and its shell approach all carry
their actual framings. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 950000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase
open RimIncidence Cutoff RoofStep Amalgam FramedTube
private theorem rb {E : Type} [TopologicalSpace E] {x y : E} (p : Path x y) (v : Loops E y) :
    toPathClass (rebase p v) = (.mk p : Arrow _ _) ▷ toPathClass v ▷ (.mk p : Arrow _ _).symm :=
  toPathClass_toLoop _

private theorem concat {E : Type} [TopologicalSpace E] {x y z : E} (a : Path x y) (b : Path y z) (c : Path x z)
    (eqn : (.mk c : Arrow _ _) = .mk a ▷ .mk b) (w : Loops E z) :
    rebase c w = rebase a (rebase b w) := by
  apply toPathClass_injective
  simp only [rb,eqn,rev_trans,Path.Homotopic.Quotient.trans_assoc]

private theorem mapped_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y z v : X}
    (p : Path x y) (a : Path y z) (d : Path z v) (f : C(X,Y)) {v' : Y} (e : v'=f v) :
    (.mk ((((p.trans a).trans d).map f.continuous).cast rfl e) : Arrow _ _) =
      .mk (p.map f.continuous) ▷ .mk (((a.trans d).map f.continuous).cast rfl e) := by
  subst v'
  simp [Path.Homotopic.Quotient.mk_map,Path.Homotopic.Quotient.trans_assoc]

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
    (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
variable {x y : F.surface.carrier} (p : Path x y) (θ : Circle) (a : Path y (entry c s θ))
local notation "O" => oldInNew c s D h
local notation "C" => oldOutside c s D h
local notation "N" => sectionMap c s D T h
local notation "oldS" => D.unitSection (.const _ 1)
local notation "newS" => (nextTube c s D T h).unitSection (.const _ 1)

/-- This equality uses only concatenation of actual paths to the positive
core. It holds even if the prepended path crosses the surgery region. -/
theorem source :
    sourceSlope c s θ (p.trans a) = rebase p (sourceSlope c s θ a) := by
  unfold sourceSlope
  apply concat
  simp [sourceReference,Path.Homotopic.Quotient.trans_assoc]

private theorem reference :
    (.mk (referencePath c s D h θ (p.trans a)) : Arrow _ _) =
      .mk (p.map (C).continuous) ▷ .mk (referencePath c s D h θ a) := by
  simp only [referencePath,Path.Homotopic.Quotient.mk_trans,←Path.Homotopic.Quotient.trans_assoc]
  apply congrArg (fun t => t ▷ _)
  apply mapped_cast

private theorem projected {Z : Type} [TopologicalSpace Z] (f : C(c.outside k s.radius,Z)) :
    (.mk ((referencePath c s D h θ (p.trans a)).map f.continuous) : Arrow _ _) =
      .mk (p.map (f.comp (C)).continuous) ▷ .mk ((referencePath c s D h θ a).map f.continuous) := by
  simpa only [Path.Homotopic.Quotient.mk_map,map_trans,Path.Homotopic.Quotient.map_comp] using
    congrArg (fun u => u.map f) (reference c s D h p θ a)

theorem old_mark (v : OldGroup c s) :
    oldMark c s D h θ (p.trans a) v = rebase (p.map (oldS).continuous) (oldMark c s D h θ a v) :=
  concat _ _ _ (projected c s D h p θ a (outsideIntoOld c s)) _

theorem old_push (w : Loops F.surface.carrier y) :
    (oldMark c s D h θ (p.trans a)).symm (onLoops oldS x (rebase p w)) =
      (oldMark c s D h θ a).symm (onLoops oldS y w) := by
  apply (oldMark c s D h θ (p.trans a)).injective
  rw [MulEquiv.apply_symm_apply,old_mark,MulEquiv.apply_symm_apply,rebase_naturality]

theorem pushout_mark (w : Loops _ (O y)) :
    pushoutMark c s D h θ (p.trans a) (rebase (p.map (O).continuous) w) =
      pushoutMark c s D h θ a w := by
  let inc := into (c.outside k s.radius)
  let v := (rebase ((referencePath c s D h θ a).map inc.continuous)).symm w
  have h₀ := concat _ _ _ (projected c s D h p θ a inc) v
  have h₁ : rebase ((referencePath c s D h θ a).map inc.continuous) v=w := MulEquiv.apply_symm_apply _ _
  apply congrArg (surgeryGroup c s)
  exact (MulEquiv.symm_apply_eq _).mpr (h₀.trans (congrArg (rebase (p.map (O).continuous)) h₁)).symm

/-- The absolute longitude at the based old parallel acquires exactly
the old-parallel basepath. Its structural knot-side coordinate is fixed. -/
theorem longitude :
    inserted c s D T h θ (p.trans a)=rebase (p.map (O).continuous) (inserted c s D T h θ a) := by
  apply (pushoutMark c s D h θ (p.trans a)).injective
  rw [pushout_mark]
  exact ((common_presentation c s D h θ (p.trans a)).2 _).trans ((common_presentation c s D h θ a).2 _).symm

private def constantStep {Z : Type} [TopologicalSpace Z] {u v : Z} (eqn : u=v) : Path u v :=
  (Path.refl u).cast rfl eqn.symm

private theorem path_square {Z : Type} [TopologicalSpace Z] {u v u' v' : Z}
    (a : Path u v) (b : Path u' v') (eu : u=u') (ev : v=v') (same : ∀t,a t=b t) :
    (.mk (constantStep eu) : Arrow _ _) ▷ .mk b = .mk a ▷ .mk (constantStep ev) := by
  subst u'; subst v'
  obtain rfl : a=b := Path.ext (funext same)
  change .refl _ ▷ _ = _ ▷ .refl _
  simp

variable (hx : x∈access c s) (hy : y∈access c s) (stay : ∀t,p t∈access c s)
include stay in
private theorem switch_square :
    (.mk (switchPath c s D T h hx) : Arrow _ _) ▷ .mk (p.map (N).continuous) =
      .mk (p.map (O).continuous) ▷ .mk (switchPath c s D T h hy) :=
  path_square _ _ (outside_section c s D T h hx).symm (outside_section c s D T h hy).symm
    (fun t => (outside_section c s D T h (stay t)).symm)

include stay in
private theorem track_square (B : ProductTube (c.replaceMap k)) (H : (N).Homotopy (B.unitSection (.const _ 1))) :
    (.mk ((switchPath c s D T h hx).trans (H.evalAt x)) : Arrow _ _) ▷ .mk (p.map (B.unitSection (.const _ 1)).continuous) =
      .mk (p.map (O).continuous) ▷ .mk ((switchPath c s D T h hy).trans (H.evalAt y)) := by
  have nat : (.mk (H.evalAt x) : Arrow _ _) ▷ (.mk p : Arrow _ _).map (B.unitSection (.const _ 1)) =
      (.mk p : Arrow _ _).map N ▷ .mk (H.evalAt y) :=
    ((FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (.mk p)).symm
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_map]
  rw [Path.Homotopic.Quotient.trans_assoc,nat,←Path.Homotopic.Quotient.trans_assoc]
  have sq := switch_square c s D T h p hx hy stay
  simp only [Path.Homotopic.Quotient.mk_map] at sq
  rw [sq,Path.Homotopic.Quotient.trans_assoc]

private theorem square_rebase {Z : Type} [TopologicalSpace Z] {u v j k : Z}
    (a : Path u j) (b : Path j k) (c : Path u v) (d : Path v k)
    (eqn : (.mk a : Arrow _ _) ▷ .mk b = .mk c ▷ .mk d) (w : Loops Z k) :
    rebase a (rebase b w) = rebase c (rebase d w) := by
  apply toPathClass_injective
  simp only [rb]
  calc
    _ = ((.mk a : Arrow _ _) ▷ .mk b) ▷ toPathClass w ▷ ((.mk a : Arrow _ _) ▷ .mk b).symm := by
      simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by rw [eqn]; simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]

include stay in
/-- Change the basepoint for any successor homotopy. This is equality on
the entire outgoing exterior group and applies to the coherent successor. -/
theorem successor (B : ProductTube (c.replaceMap k)) (H : (N).Homotopy (B.unitSection (.const _ 1)))
    (v : Loops _ (B.unitSection (.const _ 1) y)) :
    pushoutMark c s D h θ (p.trans a) (rebase ((switchPath c s D T h hx).trans (H.evalAt x))
      (rebase (p.map (B.unitSection (.const _ 1)).continuous) v)) =
    pushoutMark c s D h θ a (rebase ((switchPath c s D T h hy).trans (H.evalAt y)) v) := by
  rw [square_rebase _ _ _ _ (track_square c s D T h p hx hy stay B H),pushout_mark]

include stay in
theorem normal_mark (v : Loops _ (newS y)) :
    normalMark c s D T h θ (p.trans a) hx (rebase (p.map (newS).continuous) v) =
      normalMark c s D T h θ a hy v :=
  successor c s D T h p θ a hx hy stay _ (nextHomotopy c s D T h) v

include stay in
theorem normal_push (w : Loops F.surface.carrier y) :
    normalMark c s D T h θ (p.trans a) hx (onLoops newS x (rebase p w)) =
      normalMark c s D T h θ a hy (onLoops newS y w) := by
  rw [rebase_naturality]
  exact normal_mark c s D T h p θ a hx hy stay _

/-- Every point outside the closed surgery band admits an actual access
path to the native negative-bank basepoint, when the band complement is
path connected. No parametrization of this path is required as input. -/
theorem to_bank (conn : IsPathConnected (AnnularCut.removed (annulusSource c) s.d)ᶜ)
    (start : x∈(AnnularCut.removed (annulusSource c) s.d)ᶜ) :
    ∃ p : Path x (AnnularCutTraversal.diagram c s conn).basepoint, ∀t,p t∈access c s := by
  let U := (AnnularCut.removed (annulusSource c) s.d)ᶜ
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp conn
  let p := PathConnectedSpace.somePath (⟨x,start⟩ : U) (AnnularCutTraversal.diagram c s conn).center
  refine ⟨p.map continuous_subtype_val,fun t inside => ?_⟩
  by_contra! below
  have ht : |(c.annulus (p t).val).2|<s.d := below
  exact (p t).property ⟨c.annulus (p t).val,⟨mem_univ _,(abs_lt.mp ht).1.le,(abs_lt.mp ht).2.le⟩,
    c.annulus.left_inv inside⟩

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase.source
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase.old_push
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase.successor
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase.longitude
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.AccessRebase.to_bank
