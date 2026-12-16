module

public import Brunnian.Partner.Defs
public import Brunnian.Partner.Extension

/-!
# The marked binary operation P

We fix the two three-balls of radius 1/4 centered at ±1/2 on the first
coordinate axis. The two seam equalities use the actual markings as maps.
The embedding of the twice-punctured product gives product coordinates on
the outside boundary as well.
-/

@[expose] public section
noncomputable section

namespace Brunnian

open Set

def Marking (A : Four) (μ : V → V) : Prop := IsDiff μ (bd4 A.pts) seam

/-- Product of the identity of the circle and an affine ball parametrization. -/
def fiberBall (c r : ℝ) (x : V) : V := fun i =>
  if i.val < 2 then x i else (if i.val = 2 then c else 0) + r * x i

def leftHole := fiberBall (-(1/2)) (1/4)
def rightHole := fiberBall (1/2) (1/4)

def pairShell : Region := handle \ (leftHole '' int4 handle ∪ rightHole '' int4 handle)

/-- A geometric decomposition of `P` with the two specified marked fillings.
Only the outer face remains a boundary of `P`. -/
structure PairDiagram (A B : Four) (μ ν : V → V) (P : Four) where
  leftMark : Marking A μ
  rightMark : Marking B ν
  shell : V → V
  first : V → V
  second : V → V
  shellEmb : IsEmb shell pairShell P.pts
  firstEmb : IsEmb first A.pts (int4 P.pts)
  secondEmb : IsEmb second B.pts (int4 P.pts)
  outer : shell '' seam = bd4 P.pts
  disjoint : Disjoint (first '' A.pts) (second '' B.pts)
  leftFree : Disjoint (shell '' pairShell) (first '' int4 A.pts)
  rightFree : Disjoint (shell '' pairShell) (second '' int4 B.pts)
  leftSeam : ∀ x ∈ bd4 A.pts, first x = shell (leftHole (μ x))
  rightSeam : ∀ x ∈ bd4 B.pts, second x = shell (rightHole (ν x))
  cover : shell '' pairShell ∪ first '' A.pts ∪ second '' B.pts = P.pts

def PairProduct (A B : Four) (μ ν : V → V) (P : Four) : Prop :=
  Nonempty (PairDiagram A B μ ν P)

end Brunnian

