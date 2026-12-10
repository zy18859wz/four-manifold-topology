import EmbeddedSurfaces.Geometry.SeedSurfaceFactor
import EmbeddedSurfaces.Geometry.SeedLongitudeSubgroups

/-! Global meridional calibration of the section and the kernel and image
of the entire surface push-off in the simultaneous preliminary exterior. -/
noncomputable section
open Function Set Monoid OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
open Rim RimIncidence SectionTracks BasedDiskGroup Alexander LongitudeSubgroups

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (q : DiskAccess.outside p L (widths a s))
local notation "E" => Loops (DiskWhiskers.Exterior p L a) (DiskWhiskers.base p L a s)
local notation "J" => fun i : Fin g => DiskWhiskers.knotMap p L a s i 1 (s i).d
local notation "pos" => Multiplicative.ofAdd (1:ℤ)
local notation "edges" => DiskAssembly.edgeMap a s

/-- The common roof meridian as an element of the terminal exterior group. -/
def signedMeridian (i : Fin g) : E :=
  onLoops (CommonRoof.intoStage p L a s (List.finRange g) (List.nodup_finRange g))
    (CommonRoof.base p L a s) (CommonRoof.mu p L a s i)

variable (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
  (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = pos)
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))

include positive o v in
/-- Any array of positive local characters extends to a single character
on the actual geometric exterior which sends every common roof meridian to +1.
All local restrictions use the paths appearing in the global push-off. -/
theorem extend_characters (hg : 0 < g) :
    ∃ c : E →* Zc, (∀ i, c (signedMeridian p L a s i) = pos) ∧
      ∀ i x, c (J i x) = χ i x := by
  let m (i : Fin g) : Marking (DiskAssembly.knotGroup a s i) := {
    meridian := meridian (s i).normalCircle 1
    character := (χ i).comp (toCenter (s i)).symm.toMonoidHom
    positive := by
      change χ i ((toCenter (s i)).symm _) = _
      rw [← toCenter_meridian (s i),MulEquiv.symm_apply_apply,positive] }
  let χ₀ : PushoutI edges →* Zc := PushoutI.lift (fun i => (m i).character) (MonoidHom.id _)
    (fun i => MonoidHom.ext (character_powers (m i)))
  obtain ⟨e,hm,hk⟩ := simultaneous_exit p L a s o v hg
  refine ⟨χ₀.comp e.toMonoidHom,fun i => ?_,fun i x => ?_⟩
  · change χ₀ (e _) = _
    exact (congrArg χ₀ (hm i)).trans (PushoutI.lift_base ..)
  · change χ₀ (e _) = _
    apply (congrArg χ₀ (hk i 1 x)).trans
    exact (PushoutI.lift_of ..).trans (congrArg (χ i) ((toCenter (s i)).symm_apply_apply x))

include positive in
/-- A compatible character vanishes on the push-off of *every* surface
loop after twisting the actual local tubes to their zero-character framings. -/
theorem calibrated (c : E →* Zc) (res : ∀ i x, c (J i x) = χ i x) :
    c.comp (DiskPush.based p L a s (normalized a s T χ) q) = 1 := by
  let w := FreeGroup.lift (longitude p L a s T χ)
  have hw : c.comp w = 1 := by
    apply FreeGroup.ext_hom
    intro i
    change c (w (FreeGroup.of i)) = 1
    rw [show w (FreeGroup.of i) = longitude p L a s T χ i from FreeGroup.lift_apply_of ..]
    exact (res i _).trans ((T i).normalized_longitude (χ i) (positive i))
  rw [factor]
  apply MonoidHom.ext
  intro x
  exact DFunLike.congr_fun hw _

include o v in
/-- Calibrate relative to an already specified global character. Positivity
on any one of the actual roof meridians suffices to normalize every local
framing simultaneously. -/
theorem calibrated_for (c : E →* Zc) (i₀ : Fin g)
    (hc : c (signedMeridian p L a s i₀) = pos) :
    c.comp (DiskPush.based p L a s (normalized a s T (fun i => c.comp (J i))) q) = 1 := by
  apply calibrated p L a s T q (fun i => c.comp (J i)) _ c (fun _ _ => rfl)
  intro i
  obtain ⟨e,hm,hk⟩ := simultaneous_exit p L a s o v (Nat.zero_lt_of_lt i₀.isLt)
  have h : J i (meridian (FramedTube.endCircle (s i)) 1) = signedMeridian p L a s i₀ := by
    apply e.injective
    rw [hk i 1,toCenter_meridian,show e (signedMeridian p L a s i₀) = _ from hm i₀]
    simpa [DiskAssembly.edgeMap] using PushoutI.of_apply_eq_base edges i pos
  exact (congrArg c h).trans hc

/-- No independence assumption on the longitudes is needed to compute the
entire image, for any framing of the local arcs. -/
theorem image (T : ∀ i, FramedTube (s i)) :
    (DiskPush.based p L a s T q).range =
      Subgroup.closure (range (fun i => J i ((T i).constantLongitude 1))) := by
  let b := DiskItinerary.toCut p L (widths a s) (fun i => (s i).hd) q
  let f := (DiskDual.diskWord b).comp (onLoops BoundaryDual.inclusion q.val)
  have hf : Surjective f := (DiskItinerary.left_inverse p L (widths a s) (fun i => (s i).hd) q (fun _ => 1)).surjective
  rw [factor,MonoidHom.range_comp,show f.range = ⊤ from MonoidHom.range_eq_top.mpr hf,Subgroup.map_top]
  exact FreeGroup.range_lift_eq_closure

include positive o v in
/-- The entire image equals the subgroup generated by the actual based local
longitudes. With the local infinite-order hypothesis the kernel equals that
of inclusion of the boundary into its original handlebody. -/
theorem image_kernel (hg : 0 < g) (infinite : ∀ i, orderOf (localLongitude a s T χ i) = 0) :
    let ρ := DiskPush.based p L a s (normalized a s T χ) q
    ρ.range = longitudeSubgroup p L a s T χ ∧ ρ.ker = (onLoops BoundaryDual.inclusion q.val).ker := by
  let b := DiskItinerary.toCut p L (widths a s) (fun i => (s i).hd) q
  let inclusion := onLoops BoundaryDual.inclusion q.val
  let F := (DiskDual.diskWord b).comp inclusion
  let w := FreeGroup.lift (longitude p L a s T χ)
  have sw : Surjective F := (DiskItinerary.left_inverse p L (widths a s) (fun i => (s i).hd) q (fun _ => 1)).surjective
  have iw := words_injective p L a s T χ positive o v hg infinite
  dsimp only
  rw [factor]
  change (w.comp F).range = _ ∧ (w.comp F).ker = inclusion.ker
  constructor
  · rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr sw,Subgroup.map_top]
    exact FreeGroup.range_lift_eq_closure
  · ext x
    change w (DiskDual.freeBasis b (inclusion x)) = 1 ↔ inclusion x = 1
    rw [map_eq_one_iff w iw,map_eq_one_iff (DiskDual.freeBasis b) (DiskDual.freeBasis b).injective]

end EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.extend_characters
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.calibrated
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.calibrated_for
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.image
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.image_kernel
