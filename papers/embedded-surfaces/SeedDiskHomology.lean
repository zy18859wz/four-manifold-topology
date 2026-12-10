import SeedExteriorHomology
import RimHomology
import EmbeddedSurfaces.Geometry.SeedDiskHistory

/-! The signed Laurent module after all entries of a realized disk history.
The supplied data are covers and three meridian calibrations at each step;
a filling in the actual complement proves the missing slope evaluation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace EmbeddedSurfaces.Geometry.Seed.DiskHistory
open Rim Cutoff RimIncidence
private abbrev Λ := LaurentPolynomial ℤ
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin g → LongArc)
variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
abbrev AtStage (l : List (Fin g)) := MeridianCover (stage p L arcs l) o v

private def move {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f h : S → X}
    {oS : Orientation 2 S} {oX : Orientation 4 X} (e : f = h) (R : MeridianCover f oS oX) :
    MeridianCover h oS oX := e ▸ R
private def moveEquiv {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f h : S → X}
    {oS : Orientation 2 S} {oX : Orientation 4 X} (e : f = h) (R : MeridianCover f oS oX) :
    (move e R).AlexanderModule ≃ₗ[Λ] R.AlexanderModule := by cases e; exact LinearEquiv.refl _ _

variable {p L arcs o v}
local instance {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k) :
    PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance {k : LongArc} : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

structure Calibration {l : List (Fin g)} (P : AtStage p L arcs o v l)
    (h : l.Nodup) (i : Fin g) (hi : i ∉ l) where
  cutoff : Cutoff (arcs i)
  knot : ClassicalKnot
  knotOrientation : Orientation 1 (StandardSphere 1)
  sphereOrientation : Orientation 3 (StandardSphere 3)
  knotCover : MeridianCover knot.val knotOrientation sphereOrientation
  newCover : MeridianCover (Y := surface g) (X := StandardSphere 4) ((next p L arcs o v l h i hi).replaceMap (arcs i)) o v
  pole : StandardSphere 1
  line : Euclid 1 ≃L[ℝ] ℝ
  space : Euclid 3 ≃L[ℝ] Slice
  knotImage : Set.range (arcs i).arc = Set.range (puncturedKnot knot pole line space)
  old_one : P.inCoordinates (oldBaseChange (next p L arcs o v l h i hi) cutoff P)
    (oldMeridian (next p L arcs o v l h i hi) cutoff) = .ofAdd 1
  knot_one : knotCover.inCoordinates (sliceBaseChange cutoff knotCover (presentedComplement (arcs i) knot pole line space knotImage))
    (meridian cutoff.normalCircle 1) = .ofAdd 1
  new_one : newCover.inCoordinates (newBaseChange (next p L arcs o v l h i hi) cutoff newCover)
    (newMeridian (next p L arcs o v l h i hi) cutoff) = .ofAdd 1

namespace Calibration
variable {l : List (Fin g)} {P : AtStage p L arcs o v l} {h : l.Nodup} {i : Fin g} {hi : i ∉ l}
  (c : Calibration P h i hi)

def result : AtStage p L arcs o v (l ++ [i]) :=
  move (next_map p L arcs o v l h i hi) c.newCover

def split : c.result.AlexanderModule ≃ₗ[Λ] P.AlexanderModule × c.knotCover.AlexanderModule := by
  let e : c.result.AlexanderModule ≃ₗ[Λ] c.newCover.AlexanderModule :=
    moveEquiv (oS := o) (oX := v) (next_map p L arcs o v l h i hi) c.newCover
  exact e.trans (presentedRimSplitting (F := oriented p L arcs o v l h) (k := arcs i) (K := c.knot)
    (next p L arcs o v l h i hi) c.cutoff P c.knotCover c.newCover c.pole c.line c.space c.knotImage
    c.old_one c.knot_one c.new_one ((congrArg (P.inCoordinates (oldBaseChange (next p L arcs o v l h i hi) c.cutoff P))
      (slope p L arcs o v l h i hi c.cutoff)).trans (map_one _)))
end Calibration

/-- The newest factor is recorded at the head. The terminal product is
ordered by the chronology of the actual knot replacements. -/
def factors : List (ModuleCat.{0} Λ) → ModuleCat.{0} Λ
  | [] => ModuleCat.of Λ (Fin 0 → Λ)
  | K :: ks => ModuleCat.of Λ ((factors ks) × K)

inductive Calibrated (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin g → LongArc)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) :
    (l : List (Fin g)) → AtStage p L arcs o v l → List (ModuleCat.{0} Λ) → Type 1 where
  | start (P : AtStage p L arcs o v []) : Calibrated p L arcs o v [] P []
  | attach {l P ks} (prior : Calibrated p L arcs o v l P ks) {h i hi} (c : Calibration P h i hi) :
      Calibrated p L arcs o v (l ++ [i]) c.result (ModuleCat.of Λ c.knotCover.AlexanderModule :: ks)

def Calibrated.total {l P ks} (c : Calibrated p L arcs o v l P ks) : P.AlexanderModule ≃ₗ[Λ] factors ks := by
  induction c with
  | start P =>
    letI : Subsingleton P.AlexanderModule := Meridian.alexander_trivial p L P
    change P.AlexanderModule ≃ₗ[Λ] (Fin 0 → Λ)
    exact LinearEquiv.ofSubsingleton ..
  | attach _ c ih => exact c.split.trans (ih.prodCongr (LinearEquiv.refl _ _))
end EmbeddedSurfaces.Geometry.Seed.DiskHistory
