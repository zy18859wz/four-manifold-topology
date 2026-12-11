import SurfaceConcordance.RaisedDifferentialIdentity

/-! The oriented preimage theorem for two independent maps, followed by
the classification of compact connected smooth 1-manifolds. The positive
normal basis comes first. Only the interior of the loop parameter is used. -/
noncomputable section
namespace SurfaceConcordance
open Geometric Raised HeightSigns Set Topology
open scoped Manifold ContDiff

namespace OrientedCurve

def split : (Fin 6 → ℝ) →ₗ[ℝ] PairCoord where
  toFun u := (fun i => u (Fin.castAdd 3 i), fun i => u (Fin.natAdd 3 i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def column (F : Six) (j : Fin 6) := split (fun i => F i j)

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)

abbrev Param (S : Type*) := (S × I) × (S × I)

def coords (p z : Param S) : PairCoord :=
  (coordinatesFrom o p.1 z.1, coordinatesFrom o p.2 z.2)

def inverse (p : Param S) (u : PairCoord) : Param S :=
  (sourcePoint o p.1 u.1, sourcePoint o p.2 u.2)

def target (y : X) (z : X × I) : Fin 5 → ℝ :=
  Fin.lastCases (z.2 : ℝ) (fun j => positiveChart w y z.1 j)

/-- Defining functions for the diagonal in a fixed common target chart. -/
def normal (a b : Param S → X × I) (p : Param S) (i : Fin 5) (u : PairCoord) : ℝ :=
  target w (a p).1 (a (inverse o p u)) i - target w (a p).1 (b (inverse o p u)) i

abbrev Locus (a b : Param S → X × I) (U : Set (Param S)) :=
  {z : Param S // z ∈ U ∧ a z = b z}

/-- The velocity of a parametrized coincidence curve in positive coordinates
is the last column of a positive frame lifting the five normal basis vectors. -/
def Positive (a b : Param S → X × I) {U : Set (Param S)}
    (l : C(I,Locus a b U)) (t : I) : Prop :=
  let p := (l t).val
  ∃ F : Six, 0 < frameVolume F ∧
    HasDerivAt (fun s : ℝ => coords o p (l (projIcc 0 1 zero_le_one s)).val)
      (column F 5) t ∧
    ∀ i : Fin 5, ∀ j : Fin 6, fderiv ℝ (normal o w a b p i) (coords o p p) (column F j) =
      if i.castSucc = j then 1 else 0

end OrientedCurve

open OrientedCurve

/-- Oriented regular-preimage parametrization, in dimensions six and five.
The maps are independent and the coincidence locus is restricted to any
open set containing only interior coincidences. See docs/Oriented.md. -/
axiom External.oriented_coincidence_circle
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (a b : Param S → X × I) (U : Set (Param S)) (op : IsOpen U)
    (sa : ContMDiff pairModel (cyl 4) ∞ a) (sb : ContMDiff pairModel (cyl 4) ∞ b)
    (reg : ∀ z ∈ U, a z = b z → pairModel.IsInteriorPoint z ∧ (cyl 4).IsInteriorPoint (a z) ∧
      NormalSurjective pairModel (cyl 4) a b z)
    (q : Locus a b U) (compact : IsCompact (connectedComponent q)) :
    ∃ l : C(I,Locus a b U), l 0 = q ∧ l 1 = q ∧ InjOn l (Iio 1) ∧
      l '' (Iio 1) = connectedComponent q ∧ ∀ t : I, 0 < t → t < 1 → Positive o w a b l t

end SurfaceConcordance
