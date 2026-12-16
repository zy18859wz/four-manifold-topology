module

public import Brunnian.Background.Orientation
public import Brunnian.Background.Sums
public import Brunnian.Basis.Derived
public import Brunnian.Basis.FiniteCover

/-!
# Classical Morse inputs

Only the round heights, the connected sum construction, the Morse handle
theorem with elementary zero/one cancellation, uniqueness of orientable
one-handlebodies and Laudenbach–Poénaru enter this list. Compactness under
finite covers and pullback of orientations follow in Lean. The comparison
of the two halves uses ordinary relative smooth pasting.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Morse

structure HandleCalculus : Prop where
  regular : ∀ {X : Four}, X.Closed → Orientable X.pts → ∀ F : Atlas X.pts,
    (∀ x ∈ X.pts, F.index x ≠ some 2) →
    (∃ A : Four, A.pts = F.below ∧ A.Compact ∧ Orientable A.pts ∧ bd4 A.pts = F.seam) ∧
    (∃ B : Four, B.pts = F.above ∧ B.Compact ∧ Orientable B.pts ∧ bd4 B.pts = F.seam)
  cancel : ∀ {A : Four} {v e : ℕ}, OneBody A (v+2) e →
    ∃ k, e = k+1 ∧ OneBody A (v+1) k
  classify : ∀ {A B : Four} {g : ℕ}, OneBody A 1 g → OneBody B 1 g →
    Diffeomorphic A.pts B.pts
  extend : ∀ {A : Four} {g : ℕ}, OneBody A 1 g → BoundaryExtends A.pts

structure StandardHeights : Prop where
  fourSphere : ∃ S : Four, S.pts = sphere 4 ∧ S.Closed ∧ Morse.Model S.pts 0
  circleSphere : ∃ P : Four, P.pts = product13 ∧ P.Closed ∧ Morse.Model P.pts 1
  sumHeight : ∀ {X Y Z : Four}, X.Closed → Y.Closed → Z.Closed →
    Orientable X.pts → Orientable Y.pts → IsSum X.pts Y.pts Z.pts →
    ∀ {a b c e : ℕ} {F : Morse.Atlas X.pts} {G : Morse.Atlas Y.pts},
      F.Counts 1 a b 1 → G.Counts 1 c e 1 →
      Orientable Z.pts ∧ ∃ L : Morse.Atlas Z.pts, L.Counts 1 (a+c) (b+e) 1

theorem standard_morse (H : HandleCalculus) (G : StandardHeights) (p : KnotUnits.RelativePaste)
    (r : SmoothReplacement) : MorseInputs where
  regular := H.regular
  cancel := H.cancel
  classify := H.classify
  extend := H.extend
  glue := by
    intro X Y A B C D h k f g a b e
    exact Morse.glue p h k a b e
  fourSphere := G.fourSphere
  circleSphere := G.circleSphere
  sumExists := standard_sum_exists r
  sumHeight := G.sumHeight
  compactCover := Cover.compact
  pullOrient := fun h => h.orient

theorem standard_dimension (H : MorseInputs) : DimensionInputs where
  interior := fun i => i.maps_inside
  orient := fun i => i.orient
  orientCover := fun p => p.localDiff.orient
  jOriented := fun h => (Morse.of_j H h).1

end Brunnian
