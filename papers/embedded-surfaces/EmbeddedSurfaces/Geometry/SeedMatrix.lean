import EmbeddedSurfaces.Geometry.SeedDetectors

/-! The seams and transverse disks give two indexed systems of actual circles
whose pairings with circle-valued tests are identities and constants. -/
noncomputable section
open Set ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.Cycles
abbrev Index (g : ℕ) := Fin g ⊕ Fin g

def curve {g : ℕ} : Index g → C(Circle,surface g) := Sum.elim holeCycle diskCycle

def test {g : ℕ} : Index g → C(surface g,Circle) := Sum.elim horizontal transverseCircle

theorem diagonal {g : ℕ} (i : Index g) : (test i).comp (curve i) = ContinuousMap.id Circle := by
  ext1 z
  cases i with
  | inl j => exact horizontal_hole_self j z
  | inr j => exact transverse_disk_self j z

theorem off_diagonal {g : ℕ} {i j : Index g} (h : i ≠ j) :
    ∃ c : Circle, (test i).comp (curve j) = ContinuousMap.const _ c := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨c,hc⟩ := horizontal_hole_other (fun e => h (congrArg Sum.inl e))
      exact ⟨c,ContinuousMap.ext hc⟩
    | inr j =>
      obtain ⟨c,hc⟩ := horizontal_disk i j
      exact ⟨c,ContinuousMap.ext hc⟩
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨c,hc⟩ := transverse_hole i j
      exact ⟨c,ContinuousMap.ext hc⟩
    | inr j =>
      obtain ⟨c,hc⟩ := transverse_disk_other (fun e => h (congrArg Sum.inr e))
      exact ⟨c,ContinuousMap.ext hc⟩

end EmbeddedSurfaces.Geometry.Seed.Cycles
