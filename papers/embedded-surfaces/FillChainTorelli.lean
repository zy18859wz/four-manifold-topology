import FillChainStabilizer
import Mathlib.GroupTheory.Index

/-! Isolate precisely the part of the initial stabilizer's finiteness
left after the explicit chain-basis calculation. -/
noncomputable section
open Set
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Labels
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

/-- Restriction of the actual integral homology action to mapping classes
preserving each labelled isotopy class. -/
def restrictedHomology := (action Σ₀).comp (stabilizer Σ₀ (ordered o)).subtype

theorem finite_iff_finite_torelli_part (hg : 0<g) :
    (stabilizer Σ₀ (ordered o) : Set (MappingClass Σ₀)).Finite ↔ Finite (restrictedHomology o).ker := by
  change Finite (stabilizer Σ₀ (ordered o)) ↔ _
  rw [(restrictedHomology o).finite_iff_finite_ker_range]
  suffices Finite (restrictedHomology o).range from and_iff_left this
  let img := action Σ₀ '' (stabilizer Σ₀ (ordered o) : Set (MappingClass Σ₀))
  have : Finite img := finite_homology_image o hg
  let emb (v : (restrictedHomology o).range) : img := ⟨v.val,by
    rcases v.property with ⟨q,e⟩
    exact ⟨q.val,q.property,e⟩⟩
  exact Finite.of_injective emb (fun _ _ e => Subtype.ext (congrArg (fun v : img => v.val) e))

/-- Given dual-curve detection, the only remaining finiteness input for
extending this concrete filling chain is its stabilizer inside Torelli. -/
theorem extension_of_torelli (hg : 2≤g) (detect : DualDetection Σ₀)
    (torelli : Finite (restrictedHomology o).ker) :
    ∃ tail, let D:=ordered o ++ tail
      D.Nodup ∧ D.IsChain (MeetOnce Σ₀) ∧ (∀ d∈D, Nonseparating Σ₀ d) ∧ stabilizer Σ₀ D=⊥ :=
  extension o hg detect ((finite_iff_finite_torelli_part o (by omega)).mpr torelli)

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.finite_iff_finite_torelli_part
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.extension_of_torelli
