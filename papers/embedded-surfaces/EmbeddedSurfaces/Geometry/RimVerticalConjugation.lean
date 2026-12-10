import EmbeddedSurfaces.Geometry.RimNormalUpdate
import EmbeddedSurfaces.Paper.GeometricSurgery

/-! The based path and subgroup calculations for one vertical surgery.
The source crossing is the literal coordinate segment in the surface. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open FramedTube RimIncidence
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "S" => F.surface.carrier
local notation "E" => OpenComplement (c.replaceMap k)
local notation "O" => oldInNew c s D h
local notation "N" => sectionMap c s D T h

def slice (θ : Circle) : C(Cutoff.SliceExterior k,E) :=
  (includeProduct c).comp ((ContinuousMap.const _ θ).prodMk (ContinuousMap.id _))
private def axial (t : unitInterval) := (1-t.val)*(-s.d)+t.val*s.d
private theorem axial_bound (t : unitInterval) : |axial s t| ≤ s.d := by
  apply abs_le.mpr; dsimp only [axial]; constructor <;> nlinarith [mul_nonneg t.property.1 s.hd.le,
    mul_nonneg (sub_nonneg.mpr t.property.2) s.hd.le]

def entry (θ : Circle) := c.annulus.symm (θ,-s.d)
def exitPoint (θ : Circle) := c.annulus.symm (θ,s.d)
def crossing (θ : Circle) : Path (entry c s θ) (exitPoint c s θ) where
  toFun t := c.annulus.symm (θ,axial s t)
  continuous_toFun := (continuousOn_univ.mp (c.annulus_onto ▸ c.annulus.contMDiffOn_invFun.continuousOn)).comp
    (continuous_const.prodMk (show Continuous (axial s) by unfold axial; fun_prop))
  source' := by simp [entry,axial]
  target' := by simp [exitPoint,axial]

private theorem old_track (θ : Circle) (t : unitInterval) :
    O (crossing c s θ t) = slice c θ (oldCrossing (s:=s) 1 t) := by
  apply Subtype.ext
  change D.chart (c.annulus.symm (θ,axial s t),(1:ℂ)) =
    c.block (θ,axial s t,s.d • (((1:Circle):ℂ)))
  exact h θ _ 1 ((axial_bound s t).trans (le_add_of_nonneg_right zero_le_one)) (by simp)

private theorem new_track (θ : Circle) (t : unitInterval) :
    N (crossing c s θ t) = slice c θ (T.newCrossing 1 t) :=
  Subtype.ext (section_annulus c s D T h θ _ (axial_bound s t))

private def eqPath {Y : Type*} [TopologicalSpace Y] {x y : Y} (e : x=y) : Path x y :=
  (Path.refl x).cast rfl e.symm

def switchPath {x : S} (hx : x ∈ access c s) : Path (O x) (N x) :=
  eqPath (outside_section c s D T h hx).symm

variable {q r : F.surface.carrier} (θ : Circle)
variable (a : Path q (entry c s θ)) (b : Path (exitPoint c s θ) r)
def route : Path q r := a.trans ((crossing c s θ).trans b)

private theorem exit_eq : O (exitPoint c s θ) = slice c θ (endCircle s 1) := by
  apply Subtype.ext
  exact h θ s.d 1 (by rw [abs_of_pos s.hd]; linarith) (by simp)

/-- The common exterior basing follows the old path to the positive exit
of the crossing. -/
def exitWhisker : Path (O q) (slice c θ (endCircle s 1)) :=
  ((a.trans (crossing c s θ)).map (O).continuous).cast rfl (exit_eq c s D h θ).symm

def inserted : Loops E (O q) :=
  mapBasedLoops (slice c θ) (.mk (exitWhisker c s D h θ a)) (T.constantLongitude 1)

section Transport
variable {Y G : Type*} [TopologicalSpace Y] [Group G] (τ : Transport Y G)
private theorem val_mk {x y : Y} (p : Path x y) : τ.val (.mk p) = τ.path p := rfl

private theorem path_ext {i j k l : Y} (a : Path i j) (b : Path k l) (e : ∀ t, a t = b t) :
    τ.path a = τ.path b := by
  obtain rfl : i=k := a.source.symm.trans ((e 0).trans b.source)
  obtain rfl : j=l := a.target.symm.trans ((e 1).trans b.target)
  exact congrArg τ.path (Path.ext (funext e))

private theorem switch_one {x y : Y} (e : x=y) : τ.path (eqPath e) = 1 := by
  cases e
  exact τ.val_id x

private theorem transport_inj [PathConnectedSpace Y] (q : Y) {x y : Y} :
    Injective (fun a : Arrow x y => (Transport.ofLoops (MonoidHom.id (Loops Y q))).val a) := by
  intro a b he
  have e := congrArg (fun g : Loops Y q => (Transport.normalizedPathClass q x).symm ▷ toPathClass g ▷ Transport.normalizedPathClass q y) he
  simpa [Transport.ofLoops,Path.Homotopic.Quotient.trans_assoc] using e
end Transport

local instance : PathConnectedSpace E := surfaceComplement_pathConnected (c.replacement k)

variable (hq : q ∈ access c s) (hr : r ∈ access c s)
variable (ha : ∀ t : unitInterval, a t ∈ access c s) (hb : ∀ t : unitInterval, b t ∈ access c s)

include ha hb in

/-- Exact based single-crossing insertion. The new vertical connector is
the included based longitude followed by the former vertical connector.
The old connector lies entirely in the geometrically common outside. -/
theorem vertical_path :
    (.mk (switchPath c s D T h hq) : Arrow _ _) ▷ (Path.Homotopic.Quotient.mk (route c s θ a b)).map N =
      toPathClass (inserted c s D T h θ a) ▷ (Path.Homotopic.Quotient.mk (route c s θ a b)).map O ▷ .mk (switchPath c s D T h hr) := by
  let τ : Transport E (Loops E (O q)) := Transport.ofLoops (MonoidHom.id (Loops E (O q)))
  apply transport_inj (O q)
  change τ.val _ = τ.val _
  let j := slice (k:=k) c θ
  let old := (oldCrossing (s:=s) 1).map j.continuous
  let newP := (T.newCrossing 1).map j.continuous
  have ac : τ.path (a.map (N).continuous) = τ.path (a.map (O).continuous) :=
    path_ext τ _ _ (fun t => outside_section c s D T h (ha t))
  have bc : τ.path (b.map (N).continuous) = τ.path (b.map (O).continuous) :=
    path_ext τ _ _ (fun t => outside_section c s D T h (hb t))
  have oc : τ.path ((crossing c s θ).map (O).continuous) = τ.path old :=
    path_ext τ _ _ (old_track c s D h θ)
  have nc : τ.path ((crossing c s θ).map (N).continuous) = τ.path newP :=
    path_ext τ _ _ (new_track c s D T h θ)
  have ew : τ.path (exitWhisker c s D h θ a) = τ.path (a.map (O).continuous)*τ.path old := by
    rw [← oc,← τ.path_trans]
    apply path_ext
    intro t
    exact congrArg (fun p : Path (O q) (O (exitPoint c s θ)) => p t) (Path.map_trans a (crossing c s θ) (O).continuous)
  have lon : τ.val (toPathClass (inserted c s D T h θ a)) =
      (τ.path (a.map (O).continuous)*τ.path old) * ((τ.path old)⁻¹*τ.path newP) *
        (τ.path (a.map (O).continuous)*τ.path old)⁻¹ := by
    change τ.val ((.mk (exitWhisker c s D h θ a) : Arrow _ _) ▷
      (Path.Homotopic.Quotient.mk ((oldCrossing (s:=s) 1).symm.trans (T.newCrossing 1))).map j ▷
      (Path.Homotopic.Quotient.mk (exitWhisker c s D h θ a)).symm) = _
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,map_trans,
      map_rev,Transport.val_trans,Transport.val_symm,← Path.Homotopic.Quotient.mk_map]
    change τ.path _ * ((τ.path old)⁻¹ * τ.path newP * (τ.path _)⁻¹) = _
    rw [ew]; group
  simp only [Transport.val_trans,lon,route,Path.Homotopic.Quotient.mk_trans,map_trans,
    ← Path.Homotopic.Quotient.mk_map]
  simp only [val_mk]
  rw [show τ.path (switchPath c s D T h hq) = 1 from switch_one τ _,
    show τ.path (switchPath c s D T h hr) = 1 from switch_one τ _,ac,bc,nc,oc]
  group

private theorem compare_equal {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P]
    (f g : C(P,Y)) (e : f=g) (v : P) {q : Y} (a : Arrow q (f v)) (l : Loops Y q) (x : Loops P v) :
    mapBasedLoops g (toPathClass l ▷ a ▷ .mk (eqPath (DFunLike.congr_fun e v))) x =
      l * mapBasedLoops f a x * l⁻¹ := by
  subst g
  apply toPathClass_injective
  simp [toPathClass_mapBasedLoops,eqPath,Path.Homotopic.Quotient.trans_assoc]

section Pages
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
variable (upper : C(P,F.surface.carrier)) (lower : C(Q,F.surface.carrier))
variable (up : ∀ w, upper w ∈ access c s) (low : ∀ w, lower w ∈ access c s)
variable (x : P) (y : Q)
variable (lead : Path (upper x) (entry c s θ)) (tail : Path (exitPoint c s θ) (lower y))
variable (hl : ∀ t : unitInterval, lead t ∈ access c s) (ht : ∀ t : unitInterval, tail t ∈ access c s)

include low hl ht in
/-- The based restrictions on any two actual pages in the accessible
region. The positive connecting route across the band conjugates the
entire lower-page homomorphism by the included longitude at the exit. -/
theorem pages :
    let v := Path.Homotopic.Quotient.mk (route c s θ lead tail)
    let initial := Path.Homotopic.Quotient.mk (switchPath c s D T h (up x))
    let l := inserted c s D T h θ lead
    (∀ w : Loops P x, mapBasedLoops ((N).comp upper) initial w = onLoops ((O).comp upper) x w) ∧
    (∀ w : Loops Q y, mapBasedLoops ((N).comp lower) (initial ▷ v.map N) w =
      l * mapBasedLoops ((O).comp lower) (v.map O) w * l⁻¹) := by
  dsimp only
  have hu : (O).comp upper = (N).comp upper := ContinuousMap.ext fun z => (outside_section c s D T h (up z)).symm
  have hv : (O).comp lower = (N).comp lower := ContinuousMap.ext fun z => (outside_section c s D T h (low z)).symm
  constructor
  · intro w
    have e := compare_equal _ _ hu x (.refl _) 1 w
    simp only [toPathClass_one,Path.Homotopic.Quotient.refl_trans,one_mul,inv_one,mul_one,Based.based_refl] at e
    exact e
  · intro w
    rw [vertical_path c s D T h θ lead tail (up x) (low y) hl ht]
    exact compare_equal _ _ hv y _ _ w
end Pages

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate

#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.route
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.vertical_path

#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.pages
