import EmbeddedSurfaces.Geometry.SeedCutBallPoly
import EmbeddedSurfaces.Geometry.SeedTaperedBall
import EmbeddedSurfaces.Geometry.SeedCutBallMarked

/-! All physical disk copies can be put simultaneously as disjoint affine
ellipses in the interior of one planar face of the standard 3-cube. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

def aligned (g : ℕ) : model g ≃ₜ HeightBall.Cube :=
  (modelPoly g).trans (polyEquiv g (upperCoeff g) (lowerCoeff g) (upperCoeff_mem g) (lowerCoeff_mem g))

theorem aligned_face {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    (aligned g (face i b w)).val=((bankX i b w.val.1/radius g,1),w.val.2/16) := by
  let p := modelPoly g (face i b w)
  have e := modelPoly_face i b w
  have ex : p.val.1.val=bankX i b w.val.1 := congrArg Prod.fst e
  have ey : p.val.2.1=1 := congrArg (fun q : ℝ × Plane => q.2.1) e
  have ez : p.val.2.2=w.val.2/16 := congrArg (fun q : ℝ × Plane => q.2.2) e
  have H := polyEquiv_roof g _ _ (upperCoeff_mem g) (lowerCoeff_mem g) p ey
  rw [ex,ez] at H; exact H

/-- Conjugates the original ball marks onto the common, explicitly
parametrized affine face. -/
def straighten (g : ℕ) : HeightBall.Cube ≃ₜ HeightBall.Cube := (ball g).symm.trans (aligned g)

theorem straighten_disk {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    (straighten g (diskOnBall i b w)).val=((bankX i b w.val.1/radius g,1),w.val.2/16) := by
  change (aligned g ((ball g).symm (ball g (face i b w)))).val=_
  rw [Homeomorph.symm_apply_apply,aligned_face]

theorem aligned_interior {g : ℕ} (p : model g) (hs : level g (collapse g p).val<0)
    (hn : ∀ i : Fin g, (collapse g p).val ∉ Set.range (VerticalDisk.diskMap i)) :
    ‖(aligned g p).val‖<1 := by
  have ⟨hx,hy,hz⟩ := modelPoly_strict p hs hn
  exact polyEquiv_inner g _ _ (upperCoeff_mem g) (lowerCoeff_mem g) (modelPoly g p) hx hy hz

theorem aligned_reflect_interior {g : ℕ} (p : model g) (h : ‖(aligned g p).val‖<1) :
    level g (collapse g p).val < 0 :=
  modelPoly_reflect_height p (polyEquiv_reflect_height g _ _ (upperCoeff_mem g) (lowerCoeff_mem g) _ h)

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.aligned_face
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.straighten_disk
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.aligned_interior
