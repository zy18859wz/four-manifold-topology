import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! # Ordered insertions in paths modulo homotopy

In §§3–5 of Niu v2, each old pushed-off crossing is followed, in the
modified path, by a based positive or negative longitude. The input here
is the finite collection of old path pieces, local loops and connectors.
All arrows are homotopy classes of paths relative to their endpoints.
The local identification of a new crossing with the specified insertion
remains to be proved from the geometry of the surgery model.
-/

namespace EmbeddedSurfaces.LongitudeInsertion
open CategoryTheory
noncomputable section

variable {X : Type*} [TopologicalSpace X]
variable {x y z t b : FundamentalGroupoid X}

/-- Transport a local loop along a path to its basepoint. -/
def based (c : x ⟶ y) (L : y ⟶ y) : x ⟶ x := c ≫ L ≫ inv c

/-- A loop at the local basepoint can be inserted in either orientation. -/
def signed (positive : Bool) (L : t ⟶ t) : t ⟶ t :=
  if positive then L else inv L

/-- Reversing a modified segment gives a reversed segment and a negative
insertion based along the old segment followed by the original connector. -/
theorem reverse_crossing (κ : x ⟶ y) (c : y ⟶ t) (L : t ⟶ t) :
    inv (κ ≫ based c L) = inv κ ≫ based (κ ≫ c) (inv L) := by
  simp [based, Category.assoc]

/-- Changing the connector preserves the inserted loop whenever its
difference loop centralizes the local longitude. -/
theorem change_connector (c d : y ⟶ t) (L : t ⟶ t)
    (h : (inv c ≫ d) ≫ L = L ≫ (inv c ≫ d)) :
    based d L = based c L := by
  have h' := congrArg (fun v => c ≫ v ≫ inv d) h
  simpa [based, Category.assoc] using h'

/-- A path split at finitely many crossings. At each insertion endpoint
the connector points to the local basepoint of the longitude. A final
unmodified piece allows arbitrary terminal endpoints. -/
inductive CrossingPath (X : Type*) [TopologicalSpace X] :
    FundamentalGroupoid X → FundamentalGroupoid X → Type _ where
  | finish {x z : FundamentalGroupoid X} (tail : x ⟶ z) : CrossingPath X x z
  | cross {x y z t : FundamentalGroupoid X} (old : x ⟶ y) (connector : y ⟶ t) (longitude : t ⟶ t)
      (positive : Bool) (tail : CrossingPath X y z) : CrossingPath X x z

namespace CrossingPath

/-- Concatenate the old pieces in travel order. -/
def original : {x z : FundamentalGroupoid X} → CrossingPath X x z → (x ⟶ z)
  | _, _, .finish p => p
  | _, _, .cross p _ _ _ tail => p ≫ tail.original

/-- Concatenate after performing each local insertion at its own endpoint. -/
def modified : {x z : FundamentalGroupoid X} → CrossingPath X x z → (x ⟶ z)
  | _, _, .finish p => p
  | _, _, .cross p c L s tail => p ≫ based c (signed s L) ≫ tail.modified

/-- The ordered product of the signed longitudes, each based by the prefix
of the *original* path followed by its connector. -/
def corrections : {x z : FundamentalGroupoid X} → CrossingPath X x z → (b ⟶ x) → (b ⟶ b)
  | _, _, .finish _, _ => 𝟙 b
  | _, _, .cross p c L s tail, pre =>
    based ((pre ≫ p) ≫ c) (signed s L) ≫ tail.corrections (pre ≫ p)

/-- Move every insertion to the initial basepoint; the order is the
crossing order even when the longitudes and connectors do not commute. -/
theorem ordered_insertion (word : CrossingPath X x z) (pre : b ⟶ x) :
    pre ≫ word.modified = word.corrections pre ≫ pre ≫ word.original := by
  induction word with
  | finish p => simp [original, modified, corrections]
  | cross p c L s tail ih =>
    let k := based ((pre ≫ p) ≫ c) (signed s L)
    calc
      _ = k ≫ ((pre ≫ p) ≫ tail.modified) := by
        simp [k, based, modified, Category.assoc]
      _ = k ≫ (tail.corrections (pre ≫ p) ≫ (pre ≫ p) ≫ tail.original) :=
        congrArg (fun q => k ≫ q) (ih (pre ≫ p))
      _ = _ := by simp [k, corrections, original, Category.assoc]

end CrossingPath
end
end EmbeddedSurfaces.LongitudeInsertion
