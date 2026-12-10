import EmbeddedSurfaces.Geometry.SeedOddAccess
import EmbeddedSurfaces.Geometry.SeedHorizontal

/-! The concrete §5 odd bridging circuit Λ₂Λ₁⁻¹, with the same common
approach as the horizontal generators, before the vertical replacements. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.OddAccess
open ProductMarking PageBoundary PageProjection Horizontal RimIncidence
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] ProductMarking.actual
private theorem slice_clean {g : ℕ} {x : Page g} (h : ∀ i, x ∉ range (arc i)) (u : unitInterval) :
    (actual g).symm (x,u) ∈ DiskDual.cutSet g := by
  intro i mem
  have h' := (disk_iff _ i).mp mem
  change (actual g ((actual g).symm (x,u))).1 ∈ range (arc i) at h'
  rw [(actual g).apply_symm_apply] at h'
  exact h i h'
private theorem join {X : Type*} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z)
    (S : X → Prop) (ha : ∀ t, S (a t)) (hb : ∀ t, S (b t)) (t) : S ((a.trans b) t) := by
  rw [Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

local notation "clean" => fun x => BoundaryDual.inclusion x ∈ DiskDual.cutSet _
theorem lambda₂_clean (r : ℕ) (t : unitInterval) :
    BoundaryDual.inclusion (lambda₂ r t) ∈ DiskDual.cutSet _ := by
  unfold lambda₂
  apply join _ _ clean _ _ t
  · exact fun u => slice_clean (avoids r u) 1
  · apply join _ _ clean
    · intro u
      apply slice_clean (x:=(q₂ r).val) _ (unitInterval.symm u)
      exact (beta r).target ▸ avoids r 1
    · exact fun u => slice_clean (avoids r (unitInterval.symm u)) 0

private theorem lambda₁_clean (r : ℕ) (t : unitInterval) :
    BoundaryDual.inclusion (Horizontal.lambda (2*r+1) t) ∈ DiskDual.cutSet _ := by
  apply slice_clean (x:=south (2*r+1)) _ (unitInterval.symm t)
  exact (beta r).source ▸ avoids r 0

variable (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (a : Fin (2*r+1) → Rim.LongArc) (s : ∀ i, Rim.Cutoff (a i))
    (q : DiskAccess.outside p L (SectionTracks.widths a s))
local notation "access" => approach p L a s q

/-- Cross the second wall downwards; return along the preferred first wall. -/
def circuit : Path q.val q.val :=
  (access).trans (((lambda₂ r).trans (Horizontal.lambda (2*r+1)).symm).trans (access).symm)

theorem circuit_clean (t : unitInterval) :
    BoundaryDual.inclusion (circuit r p L a s q t) ∈ DiskDual.cutSet _ := by
  have ha (u) : BoundaryDual.inclusion (access u) ∈ DiskDual.cutSet _ :=
    (cleanApproach p L a s q u).property
  let w := (lambda₂ r).trans (Horizontal.lambda (2*r+1)).symm
  exact join (access) (w.trans (access).symm) clean ha (join w (access).symm clean (join (lambda₂ r) (Horizontal.lambda (2*r+1)).symm clean (lambda₂_clean r)
    (fun u => lambda₁_clean r (unitInterval.symm u))) (fun u => ha (unitInterval.symm u))) t

/-- The original based bridging circuit is killed by the geometric push-off
after all preliminary replacements; no orientation or knot-group premises. -/
theorem preliminary_letter (T : ∀ i, Rim.FramedTube (s i)) :
    DiskPush.based p L a s T q (toLoop (.mk (circuit r p L a s q))) = 1 := by
  let cut := DiskItinerary.toCut p L (SectionTracks.widths a s) (fun i => (s i).hd) q
  let b := circuit r p L a s q
  let z : Path cut cut := {
    toFun := fun t => ⟨BoundaryDual.inclusion (b t),circuit_clean r p L a s q t⟩
    continuous_toFun := (BoundaryDual.inclusion.continuous.comp b.continuous).subtype_mk _
    source' := Subtype.ext (congrArg BoundaryDual.inclusion b.source)
    target' := Subtype.ext (congrArg BoundaryDual.inclusion b.target) }
  have ez : onLoops BoundaryDual.inclusion q.val (toLoop (.mk b)) = onLoops (into _) cut (toLoop (.mk z)) := rfl
  have null : onLoops BoundaryDual.inclusion q.val (toLoop (.mk b))=1 := by
    exact ez.trans ((congrArg (onLoops (into _) cut) (Subsingleton.elim (toLoop (.mk z)) 1)).trans (map_one _))
  rw [SurfaceFactor.factor]
  let W := FreeGroup.lift (fun i => DiskWhiskers.knotMap p L a s i 1 (s i).d ((T i).constantLongitude 1))
  exact (congrArg (W.comp (DiskDual.diskWord cut)) null).trans (map_one _)

end EmbeddedSurfaces.Geometry.Seed.OddAccess
#print axioms EmbeddedSurfaces.Geometry.Seed.OddAccess.preliminary_letter
