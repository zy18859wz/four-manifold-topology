import SurfaceConcordance.ProductStatement
import SurfaceConcordance.HeightSigns
import SurfaceConcordance.RaisedLocus
import SurfaceConcordance.SignedTarget

/-! Derivatives at the two actual preimages in oriented charts of the
surface and the four-manifold. Both sheets use the same target chart.
The quotient assigns a single signed term to each unordered double point. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Geometric
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I)) (h : C(S × I,ℝ))

def positiveChart {T : Type*} [TopologicalSpace T] {n : ℕ} [ChartedSpace (Euc n) T]
    (a : OrientedAtlas n T) (x : T) := (a.covers x).choose

theorem positiveChart_spec {T : Type*} [TopologicalSpace T] {n : ℕ} [ChartedSpace (Euc n) T]
    (a : OrientedAtlas n T) (x : T) :
    positiveChart a x ∈ a.charts ∧ x ∈ (positiveChart a x).source := (a.covers x).choose_spec

def sourceCoord (p : S × I) : Fin 3 → ℝ :=
  Fin.lastCases (p.2 : ℝ) (fun j => positiveChart o p.1 p.1 j)

def sourcePoint (p : S × I) (u : Fin 3 → ℝ) : S × I :=
  ((positiveChart o p.1).symm (WithLp.toLp 2 (fun j => u j.castSucc)),
   Set.projIcc 0 1 zero_le_one (u (Fin.last 2)))

theorem sourcePoint_coord (p : S × I) : sourcePoint o p (sourceCoord o p) = p := by
  apply Prod.ext
  · change (positiveChart o p.1).symm _ = p.1
    convert (positiveChart o p.1).left_inv (positiveChart_spec o p.1).2 using 2
    ext j
    simp [sourceCoord]
  · change Set.projIcc 0 1 zero_le_one _ = p.2
    change Set.projIcc 0 1 zero_le_one (p.2 : ℝ) = p.2
    simp

def raisedCoord (y : X) (p : S × I) : Fin 6 → ℝ :=
  Fin.lastCases ((A p).2 : ℝ) (Fin.lastCases (h p) (fun j => positiveChart w y (A p).1 j))

def sheetDerivative (p : S × I) (y : X) : Matrix (Fin 6) (Fin 3) ℝ :=
  fun i j => (fderiv ℝ (fun u => raisedCoord w A h y (sourcePoint o p u))
    (sourceCoord o p) (Pi.single j 1)) i

def joinSheets (u v : Matrix (Fin 6) (Fin 3) ℝ) : HeightSigns.Six := fun i j =>
  if hj : j.val < 3 then u i ⟨j.val,hj⟩ else v i ⟨j.val-3,by omega⟩

theorem joinSheets_swap (u v : Matrix (Fin 6) (Fin 3) ℝ) :
    joinSheets v u = (joinSheets u v).submatrix id HeightSigns.switchSheets := by
  ext i j
  fin_cases j <;> rfl

def doubleMatrix (q : OrderedDouble (map A h)) : HeightSigns.Six :=
  let y := (A q.val.1).1
  joinSheets (sheetDerivative o w A h q.val.1 y) (sheetDerivative o w A h q.val.2 y)

theorem doubleMatrix_swap (q : OrderedDouble (map A h)) :
    doubleMatrix o w A h q.swap = (doubleMatrix o w A h q).submatrix id HeightSigns.switchSheets := by
  have e := congrArg Prod.fst (((map_eq A h _ _).mp q.property.2).1)
  change joinSheets (sheetDerivative _ _ _ _ _ (A q.val.2).1) (sheetDerivative _ _ _ _ _ (A q.val.2).1) = _
  rw [← e]
  exact joinSheets_swap _ _

def integerSign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem integerSign_neg (x : ℝ) : integerSign (-x) = -integerSign x := by
  rcases lt_trichotomy x 0 with n|rfl|p
  · simp [integerSign,n,not_lt.mpr n.le]
  · simp [integerSign]
  · simp [integerSign,p,not_lt.mpr p.le]

def intersectionSign (q : OrderedDouble (map A h)) : ℤ :=
  integerSign (HeightSigns.frameVolume (doubleMatrix o w A h q))

theorem intersectionSign_swap (q : OrderedDouble (map A h)) :
    intersectionSign o w A h q.swap = -intersectionSign o w A h q := by
  unfold intersectionSign
  rw [doubleMatrix_swap, HeightSigns.frameVolume_eq, HeightSigns.det_switchSheets,HeightSigns.frameVolume_eq, integerSign_neg]

variable [TopologicalSpace E] [PathConnectedSpace E]
  (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (A z).1)

def pointIndex (q : OrderedDouble (map A h)) : SignedTarget.Index (pointedSubgroup p v) :=
  (SpatialCount.mapLabel p v A L hL (project A h _ (map_eq A h) q),0)

theorem pointIndex_swap (q : OrderedDouble (map A h)) :
    pointIndex A h p v L hL q.swap = SignedTarget.reverse _ (pointIndex A h p v L hL q) := by
  exact Prod.ext (fiberPairLabel_swap p v (SpatialCount.spatialEq p A L hL (project A h _ (map_eq A h) q))) (by simp [pointIndex,SignedTarget.reverse])

/-- The integer sign and the ordered group label change together under
sheet reversal. This makes the term a function of the unordered point. -/
def signedPoint : UnorderedDouble (map A h) → SignedTarget.Target (pointedSubgroup p v) :=
  Quotient.lift (fun q => intersectionSign o w A h q •
    SignedTarget.basisClass _ (pointIndex A h p v L hL q)) (by
      intro q r
      rintro (rfl|rfl)
      · rfl
      · rw [intersectionSign_swap, pointIndex_swap, SignedTarget.signed_reverse])

def signedPointSum [Finite (UnorderedDouble (map A h))] : SignedTarget.Target (pointedSubgroup p v) :=
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  ∑ q, signedPoint o w A h p v L hL q
end SurfaceConcordance.Raised
