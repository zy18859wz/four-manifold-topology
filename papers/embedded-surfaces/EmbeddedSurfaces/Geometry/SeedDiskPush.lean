import EmbeddedSurfaces.Geometry.SeedSectionTracks
import EmbeddedSurfaces.Geometry.RimTubeTwist

/-! Actual based push-offs of disk-dual loops in the complete preliminary
embedding. At the common roof basepoint their values are the images under
specific inclusions of character-zero framed longitudes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.DiskPush
open Rim RimIncidence SectionTracks
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
local notation "O" => DiskAccess.outside p L (widths a s)
local notation "S" => DiskSection.sectionMap p L a s T
local notation "b₀" => DiskWhiskers.base p L a s

/-- Base the entire surface section at the same roof point as all knot pieces. -/
def based (q : O) : Loops (surface g) q.val →* Loops (DiskWhiskers.Exterior p L a) b₀ :=
  mapBasedLoops S (.mk (accessWhisker p L a s T q))

private theorem splice {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y,Z)) {q u v : Y} {b : Z} (w : Path b (f q)) (e : Path b (f u)) (l : Path b (f v))
    (a : Path q u) (k : Path u v) (c : Path q v)
    (ha : Path.Homotopic.Quotient.mk w ▷ .mk (a.map f.continuous) = .mk e)
    (hc : Path.Homotopic.Quotient.mk w ▷ .mk (c.map f.continuous) = .mk l) :
    mapBasedLoops f (.mk w) (toLoop (.mk (a.trans (k.trans c.symm)))) =
      toLoop (.mk e ▷ .mk (k.map f.continuous) ▷ (Path.Homotopic.Quotient.mk l).symm) := by
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops]
  simp only [toPathClass_toLoop,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,map_trans,map_rev,Path.Homotopic.Quotient.mk_map] at *
  rw [←ha,←hc,rev_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]

theorem generator (q : O) (i : Fin g) (z : Circle) :
    based p L a s T q (toLoop (.mk (DiskItinerary.loop p L _ (fun j => (s j).hd) q i z))) =
    DiskWhiskers.knotMap p L a s i 1 (s i).d ((T i).constantLongitude 1) := by
  let ent := DiskItinerary.entry p L (widths a s) i z
  let leave := DiskItinerary.exitPoint p L (widths a s) i z
  let A := DiskItinerary.access p L _ (fun j => (s j).hd) q ent
  let B := DiskItinerary.access p L _ (fun j => (s j).hd) q leave
  let K := DiskItinerary.track p L (widths a s) i z
  exact (splice S (accessWhisker p L a s T q) (accessWhisker p L a s T ent)
    (accessWhisker p L a s T leave) (A.map continuous_subtype_val) K (B.map continuous_subtype_val)
    (access_track p L a s T A) (access_track p L a s T B)).trans (based_crossing p L a s T i z)

/-- Equality for *every* word in the actual based loops, independently of
the external angle chosen for each of its disk crossings. -/
theorem on_free_group (q : O) (z : Fin g → Circle) :
    (based p L a s T q).comp (DiskItinerary.generators p L _ (fun j => (s j).hd) q z) =
    FreeGroup.lift (fun i => DiskWhiskers.knotMap p L a s i 1 (s i).d ((T i).constantLongitude 1)) := by
  apply FreeGroup.ext_hom
  intro i
  change based p L a s T q ((FreeGroup.lift _) (FreeGroup.of i)) = _
  erw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  exact generator p L a s T q i (z i)

/-- For all disks simultaneously choose the integer twists making the local
longitude have character zero. Both based free subgroups of the original
surface then have precisely the same push-off on corresponding words. -/
theorem normalized (q : O) (z z' : Fin g → Circle)
    (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
    (hm : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1) :
    let tubes := fun i => (T i).normalizedTube (χ i)
    let G := fun angles => DiskItinerary.generators p L (widths a s) (fun i => (s i).hd) q angles
    let ρ := based p L a s tubes q
    let ℓ := fun i => (tubes i).constantLongitude 1
    Function.Injective (G z) ∧ Function.Injective (G z') ∧
      (∀ i, χ i (ℓ i) = 1) ∧
      ρ.comp (G z) = FreeGroup.lift (fun i => DiskWhiskers.knotMap p L a s i 1 (s i).d (ℓ i)) ∧
      ρ.comp (G z') = ρ.comp (G z) := by
  dsimp only
  refine ⟨(DiskItinerary.left_inverse p L _ _ q z).injective,
    (DiskItinerary.left_inverse p L _ _ q z').injective,
    fun i => (T i).normalized_longitude (χ i) (hm i),on_free_group p L a s _ q z,?_⟩
  rw [on_free_group,on_free_group]

end EmbeddedSurfaces.Geometry.Seed.DiskPush
