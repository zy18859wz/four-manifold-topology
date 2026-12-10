import EmbeddedSurfaces.Geometry.SeedSurfaceFactorCover
import EmbeddedSurfaces.Geometry.SeedDiskPush
import EmbeddedSurfaces.Topology.BasedNaturality

/-! Factorization of the entire preliminary push-off through its original
handlebody. Both homomorphisms are based on actual geometric maps. -/
noncomputable section
open Set Function Topology ContinuousMap
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
open Rim RimIncidence SectionTracks
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (d : Fin g → ℝ)
local notation "O" => DiskAccess.outside p L d
local notation "A" => DiskAccess.annulus p L

/-- Retract the open annulus axially to its positive exit circle, in the
surface outside all open disk-crossing bands. -/
private def exit (i : Fin g) : C(side p L i,O) :=
  ⟨fun x => DiskItinerary.exitPoint p L d i ((readSide p L i x).1),by
    apply Continuous.subtype_mk
    exact (DiskAccess.write_cont p L i).comp
      ((continuous_fst.comp (readSide p L i).continuous).prodMk continuous_const)⟩

private def exitHomotopy (i : Fin g) :
    (into (side p L i)).Homotopy ((into O).comp (exit p L d i)) where
  toFun w := (A i).symm ((readSide p L i w.2).1,
    (1-w.1.val)*(readSide p L i w.2).2+w.1.val*d i)
  continuous_toFun := (DiskAccess.write_cont p L i).comp
    ((continuous_fst.comp ((readSide p L i).continuous.comp continuous_snd)).prodMk (by fun_prop))
  map_zero_left x := by simpa [readSide] using (A i).left_inv x.property
  map_one_left x := by simp [exit,DiskItinerary.exitPoint]

private theorem based_one {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U,V)) {u : U} {v : V} (b : Arrow v (f u)) (m : Loops U u)
    (h : onLoops f u m = 1) : mapBasedLoops f b m = 1 := by
  have e := congrArg toPathClass h
  change (toPathClass m).map f = .refl _ at e
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops,e]
  simp

private theorem homotopic_one {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {f h : C(U,V)} (H : f.Homotopy h) {u : U} {v : V} (b : Arrow v (f u))
    (m : Loops U u) (e : onLoops h u m = 1) : mapBasedLoops f b m = 1 := by
  let t := Path.Homotopic.Quotient.mk (H.evalAt u)
  have k := Based.homotopy H u (b ▷ t) m
  have c : (b ▷ t) ▷ t.symm = b := by simp
  change mapBasedLoops f ((b ▷ t) ▷ t.symm) m = _ at k
  rw [c] at k
  exact k.trans (based_one _ _ _ e)

private theorem const_one {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (v : V) (u : U) (m : Loops U u) : onLoops (ContinuousMap.const U v) u m = 1 := by
  let f := ContinuousMap.const U (() : Unit)
  let h := ContinuousMap.const Unit v
  change onLoops (h.comp f) u m = _
  rw [onLoops_comp,Subsingleton.elim (onLoops f u m) 1,map_one]

variable (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
local notation "W" => DiskAccess.outside p L (widths a s)
local notation "S" => DiskSection.sectionMap p L a s T
local notation "b₀" => DiskWhiskers.base p L a s

private theorem vertex {U : Type*} [TopologicalSpace U] (f : C(U,surface g)) (r : C(U,W))
    (H : f.Homotopy ((into W).comp r)) {x : U} (q : W) (b : Arrow q.val (f x)) (m : Loops U x) :
    DiskPush.based p L a s T q (mapBasedLoops f b m) = 1 ∧
    onLoops BoundaryDual.inclusion q.val (mapBasedLoops f b m) = 1 := by
  constructor
  · change mapBasedLoops S _ (mapBasedLoops f b m) = 1
    rw [Based.compose]
    let h := ((ContinuousMap.Homotopy.refl S).comp H).trans
      (((accessCone p L a s T).compContinuousMap r).symm)
    exact homotopic_one h _ m (const_one b₀ x m)
  · rw [← Based.based_refl, Based.compose]
    apply homotopic_one ((ContinuousMap.Homotopy.refl BoundaryDual.inclusion).comp H)
    let t := (DiskItinerary.toCut p L (widths a s) (fun i => (s i).hd)).comp r
    change onLoops ((into (DiskDual.cutSet g)).comp t) x m = 1
    rw [onLoops_comp,Subsingleton.elim (onLoops t x m) 1,map_one]

/-- The actual based push-off on every surface loop first includes the
surface into the solid handlebody, reads its signed disk word there, and
substitutes the corresponding geometrically included based longitudes. -/
theorem factor (q : W) :
    DiskPush.based p L a s T q =
      (FreeGroup.lift (fun i => DiskWhiskers.knotMap p L a s i 1 (s i).d ((T i).constantLongitude 1))).comp
      ((DiskDual.diskWord (DiskItinerary.toCut p L _ (fun i => (s i).hd) q)).comp
        (onLoops BoundaryDual.inclusion q.val)) := by
  let P := star p L (widths a s) (fun i => (s i).hd) q
  let D := DiskDual.diskWord (DiskItinerary.toCut p L (widths a s) (fun i => (s i).hd) q)
  let Wₗ := FreeGroup.lift (fun i => DiskWhiskers.knotMap p L a s i 1 (s i).d ((T i).constantLongitude 1))
  apply P.unique_lift
  · apply MonoidHom.ext
    intro m
    obtain ⟨h,k⟩ := vertex p L a s T (into P.U) (DiskAccess.retract p L (widths a s))
      (DiskAccess.clearHomotopy p L (widths a s)) (x:=P.center) q (.refl _) m
    change DiskPush.based p L a s T q (mapBasedLoops _ _ m) =
      Wₗ (D (onLoops BoundaryDual.inclusion q.val (mapBasedLoops _ _ m)))
    exact h.trans (((congrArg Wₗ ((congrArg D k).trans D.map_one)).trans Wₗ.map_one).symm)
  · intro i
    apply MonoidHom.ext
    intro m
    obtain ⟨h,k⟩ := vertex p L a s T (into (P.V i)) (exit p L (widths a s) i)
      (exitHomotopy p L (widths a s) i) (x:=P.sideBasepoint i) q (P.connectingPath i P.preferred) m
    change DiskPush.based p L a s T q (mapBasedLoops _ _ m) =
      Wₗ (D (onLoops BoundaryDual.inclusion q.val (mapBasedLoops _ _ m)))
    exact h.trans (((congrArg Wₗ ((congrArg D k).trans D.map_one)).trans Wₗ.map_one).symm)
  · intro i b
    cases b
    · have h : P.stableLetter i false = 1 := P.stableLetter_preferred i
      rw [h,map_one,map_one]
    · change DiskPush.based p L a s T q (P.stableLetter i true) =
        Wₗ (D (onLoops BoundaryDual.inclusion q.val (P.stableLetter i true)))
      dsimp only [P,Wₗ,D]
      rw [letter,DiskPush.generator,DiskItinerary.inclusion_loop,DiskDual.word_dual,FreeGroup.lift_apply_of]

end EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.factor
