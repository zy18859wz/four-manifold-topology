import EmbeddedSurfaces.Geometry.NormalCollarSection
import EmbeddedSurfaces.Geometry.SeedNormalGerm
import EmbeddedSurfaces.Geometry.SeedSurfaceFactorCalibration

/-! Actual normal-bundle sections for the preliminary surface, from its
embedded positive collar. The based comparison uses a single path common to
all loops. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
open Rim RimIncidence DiskHistory SectionTracks LongitudeSubgroups
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (q : DiskAccess.outside p L (widths a s))
local notation "S" => DiskSection.sectionMap p L a s T
local notation "E" => DiskWhiskers.Exterior p L a
local notation "roof" => DiskWhiskers.base p L a s
local notation "J" => fun i : Fin g => DiskWhiskers.knotMap p L a s i 1 (s i).d

/-- The collar endpoint is freely homotopic, in the actual exterior, to a
true unit-circle graph in every product tube of the surface. -/
theorem normal_parallel (D : ProductTube (preliminary p L a)) :
    ∃ u : C(surface g,Circle), Nonempty ((S).Homotopy (D.unitSection u)) := by
  let c : C(surface g × unitInterval,StandardSphere 4) :=
    ⟨fun x => DiskSection.parallel p L a s T x.1 x.2,DiskSection.parallel_continuous p L a s T⟩
  exact D.section_of_collar c (DiskSection.parallel_zero p L a s T)
    (fun x _ h => DiskSection.parallel_avoids p L a s T x h)

/-- Rotation of the original product framing makes the genuine normal
section the constant real section. One roof-to-section path bases this
normal push-off identically with the collar push-off on every surface loop. -/
theorem based_normal (D : ProductTube (preliminary p L a)) :
    ∃ u : C(surface g,Circle),
      let h := (D.reframe u).unitSection (ContinuousMap.const _ 1)
      ∃ b : Arrow roof (h q.val), mapBasedLoops h b = DiskPush.based p L a s T q := by
  obtain ⟨u,⟨H⟩⟩ := normal_parallel p L a s T D
  refine ⟨u,?_⟩
  dsimp only
  rw [D.reframe_section]
  let b := Path.Homotopic.Quotient.mk (accessWhisker p L a s T q)
  let t := Path.Homotopic.Quotient.mk (H.evalAt q.val)
  refine ⟨b ▷ t,MonoidHom.ext (fun x => ?_)⟩
  have e := Based.homotopy H q.val (b ▷ t) x
  have k : (b ▷ t) ▷ t.symm = b := by simp
  change mapBasedLoops S ((b ▷ t) ▷ t.symm) x = _ at e
  rw [k] at e
  exact e.symm

/-- A prescribed character positive on one geometric meridian selects a
true normal section of the complete tube whose based map is the entire
preliminary collar push-off and which has zero character on every loop. -/
theorem calibrated_normal (D : ProductTube (preliminary p L a))
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
    (c : Loops E roof →* Zc) (i₀ : Fin g) (hc : c (signedMeridian p L a s i₀) = .ofAdd 1) :
    ∃ u : C(surface g,Circle),
      let h := (D.reframe u).unitSection (ContinuousMap.const _ 1)
      ∃ b : Arrow roof (h q.val),
        mapBasedLoops h b = DiskPush.based p L a s (normalized a s T (fun i => c.comp (J i))) q ∧
        c.comp (mapBasedLoops h b) = 1 := by
  obtain ⟨u,b,he⟩ := based_normal p L a s (normalized a s T (fun i => c.comp (J i))) q D
  refine ⟨u,b,he,?_⟩
  rw [he]
  exact calibrated_for p L a s T q o v c i₀ hc

/-- The complete normal tube and common basing are both constructed. Its
actual constant-direction section induces the longitude substitution of the
handlebody word of every input loop and has identically zero character. -/
theorem normal_push (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
    (c : Loops E roof →* Zc) (i₀ : Fin g) (hc : c (signedMeridian p L a s i₀) = .ofAdd 1) :
    let T₀ := normalized a s T (fun i => c.comp (J i))
    ∃ D : ProductTube (preliminary p L a),
      let h := D.unitSection (ContinuousMap.const _ 1)
      ∃ b : Arrow roof (h q.val),
        mapBasedLoops h b = DiskPush.based p L a s T₀ q ∧
        mapBasedLoops h b =
          (FreeGroup.lift (fun i => J i ((T₀ i).constantLongitude 1))).comp
            ((DiskDual.diskWord (DiskItinerary.toCut p L _ (fun i => (s i).hd) q)).comp
              (onLoops BoundaryDual.inclusion q.val)) ∧
        c.comp (mapBasedLoops h b) = 1 := by
  let D := NormalGerm.productTube p L a s T
  obtain ⟨u,b,he,hχ⟩ := calibrated_normal p L a s T q D o v c i₀ hc
  exact ⟨D.reframe u,b,he,he.trans (factor p L a s _ q),hχ⟩

end EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.normal_parallel
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.based_normal
#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.calibrated_normal

#print axioms EmbeddedSurfaces.Geometry.Seed.SurfaceFactor.normal_push
