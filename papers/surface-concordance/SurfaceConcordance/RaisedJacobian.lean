import SurfaceConcordance.RaisedInverse
import Mathlib.LinearAlgebra.Determinant

/-! The Jacobian at a raised double point in the common oriented chart.
The second block of source vectors is negated before differentiating the
difference. This exactly recovers the two positive sheet blocks used for
the oriented local intersection sign. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Geometric Topology
set_option maxRecDepth 4096

def signedSplit : (Fin 6 → ℝ) ≃ₗ[ℝ] PairCoord where
  toFun u := (fun i => u (Fin.castAdd 3 i), fun i => -u (Fin.natAdd 3 i))
  invFun p := Fin.append p.1 (-p.2)
  map_add' u v := by
    apply Prod.ext <;> funext i <;> simp [add_comm]
  map_smul' a u := by
    apply Prod.ext <;> funext i <;> simp
  left_inv u := by
    change Fin.append (fun i : Fin 3 => u (Fin.castAdd 3 i))
      (fun i : Fin 3 => - -u (Fin.natAdd 3 i)) = u
    simp only [neg_neg]
    exact Fin.append_castAdd_natAdd
  right_inv p := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left p.1 (-p.2) i
    · change -Fin.append p.1 (-p.2) (Fin.natAdd 3 i) = p.2 i
      rw [Fin.append_right,Pi.neg_apply,neg_neg]

theorem signedSplit_first (j : Fin 3) :
    signedSplit (Pi.single (Fin.castAdd 3 j) 1) = (Pi.single j 1,0) := by
  apply Prod.ext <;> funext i <;> simp [signedSplit, Pi.single_apply, Fin.ext_iff]
  omega

theorem signedSplit_second (j : Fin 3) :
    signedSplit (Pi.single (Fin.natAdd 3 j) 1) = (0,-Pi.single j 1) := by
  apply Prod.ext <;> funext i <;> simp [signedSplit, Pi.single_apply, Fin.ext_iff]
  omega

abbrev SheetSpace := Fin 3 → ℝ
abbrev CommonSpace := Fin 6 → ℝ

theorem first_column {f g : SheetSpace → CommonSpace} {a b : SheetSpace}
    {D : PairCoord →L[ℝ] CommonSpace}
    (der : HasFDerivAt (fun p : PairCoord => f p.1 - g p.2) D (a,b)) (v : SheetSpace) :
    D (v, 0) = fderiv ℝ f a v := by
  have c := (der.comp a ((hasFDerivAt_id (𝕜:=ℝ) a).prodMk
    (hasFDerivAt_const b a (𝕜:=ℝ)))).add_const (g b)
  simp only [Function.comp_def,id_eq,sub_add_cancel] at c
  rw [c.fderiv]
  rfl

theorem second_column {f g : SheetSpace → CommonSpace} {a b : SheetSpace}
    {D : PairCoord →L[ℝ] CommonSpace}
    (der : HasFDerivAt (fun p : PairCoord => f p.1 - g p.2) D (a,b)) (v : SheetSpace) :
    D (0, -v) = fderiv ℝ g b v := by
  have c := (der.comp b ((hasFDerivAt_const a b (𝕜:=ℝ)).prodMk
    (hasFDerivAt_id (𝕜:=ℝ) b))).const_sub (f a)
  simp only [Function.comp_def,sub_sub_cancel] at c
  rw [c.fderiv,show ((0, -v) : PairCoord) = -((0,v) : PairCoord) by simp, map_neg]
  rfl

theorem difference_matrix {f g : SheetSpace → CommonSpace} {a b : SheetSpace}
    {D : PairCoord →L[ℝ] CommonSpace}
    (der : HasFDerivAt (fun p : PairCoord => f p.1 - g p.2) D (a,b)) :
    LinearMap.toMatrix' (D.toLinearMap.comp signedSplit.toLinearMap) =
      joinSheets (fun i j => fderiv ℝ f a (Pi.single j 1) i)
        (fun i j => fderiv ℝ g b (Pi.single j 1) i) := by
  ext i j
  change D (signedSplit (Pi.single j 1)) i = _
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    rw [signedSplit_first,first_column der]
    simp [joinSheets,k.isLt]
  · intro k
    rw [signedSplit_second,second_column der]
    simp [joinSheets]

theorem det_split_iff (D : PairCoord →L[ℝ] CommonSpace) :
    (LinearMap.toMatrix' (D.toLinearMap.comp signedSplit.toLinearMap)).det ≠ 0 ↔
      Function.Bijective D := by
  rw [LinearMap.det_toMatrix', ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  exact Function.Bijective.of_comp_iff D signedSplit.bijective

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I)) (h : C(S × I,ℝ))

/-- At an actual lifted double point, the signed splitting of the
sheet-difference derivative has precisely the two original sheet matrices. -/
theorem doubleMatrix_eq (r : OrderedDouble (map A h))
    (D : PairCoord →L[ℝ] (Fin 6 → ℝ))
    (der : let q := project A h _ (map_eq A h) r
           HasFDerivAt (differenceAt o w A h q) D (pairCoordinates o A q q)) :
    doubleMatrix o w A h r = LinearMap.toMatrix' (D.toLinearMap.comp signedSplit.toLinearMap) := by
  let sheet := fun (p : S × I) u => raisedCoord w A h (A r.val.1).1 (sourcePoint o p u)
  exact (difference_matrix (f:=sheet r.val.1) (g:=sheet r.val.2)
    (a:=sourceCoord o r.val.1) (b:=sourceCoord o r.val.2) der).symm

/-- The determinant used in the signed count detects invertibility of
the actual differential, with no coordinate regularity beyond differentiability. -/
theorem volume_iff_invertible (r : OrderedDouble (map A h))
    (diff : let q := project A h _ (map_eq A h) r
            DifferentiableAt ℝ (differenceAt o w A h q) (pairCoordinates o A q q)) :
    HeightSigns.frameVolume (doubleMatrix o w A h r) ≠ 0 ↔
      let q := project A h _ (map_eq A h) r
      ∃ e : PairCoord ≃L[ℝ] (Fin 6 → ℝ),
        HasFDerivAt (differenceAt o w A h q) (e : PairCoord →L[ℝ] (Fin 6 → ℝ))
          (pairCoordinates o A q q) := by
  let q := project A h _ (map_eq A h) r
  let D := fderiv ℝ (differenceAt o w A h q) (pairCoordinates o A q q)
  have der : HasFDerivAt (differenceAt o w A h q) D (pairCoordinates o A q q) :=
    diff.hasFDerivAt
  rw [HeightSigns.frameVolume_eq, doubleMatrix_eq o w A h r D der, det_split_iff]
  constructor
  · intro bij
    exact ⟨(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv,der⟩
  · rintro ⟨e,he⟩
    rw [show D = (e : PairCoord →L[ℝ] (Fin 6 → ℝ)) from he.fderiv]
    exact e.bijective

theorem invertible_of_volume (q : OrderedDouble A) (zero : delta A h q = 0)
    (smooth : ContDiffAt ℝ 1 (differenceAt o w A h q) (pairCoordinates o A q q))
    (nonzero : ∀ r : OrderedDouble (map A h), HeightSigns.frameVolume (doubleMatrix o w A h r) ≠ 0) :
    ∃ e : PairCoord ≃L[ℝ] (Fin 6 → ℝ),
      HasFDerivAt (differenceAt o w A h q) (e : PairCoord →L[ℝ] (Fin 6 → ℝ))
        (pairCoordinates o A q q) := by
  let r : OrderedDouble (map A h) :=
    ⟨q.val, q.property.1, (map_eq A h _ _).mpr ⟨q.property.2,sub_eq_zero.mp zero⟩⟩
  exact (volume_iff_invertible o w A h r (smooth.differentiableAt one_ne_zero)).mp (nonzero r)

theorem simple_of_volume
    (smooth : ∀ q : OrderedDouble A, delta A h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A h q) (pairCoordinates o A q q))
    (nonzero : ∀ r : OrderedDouble (map A h), HeightSigns.frameVolume (doubleMatrix o w A h r) ≠ 0)
    (q : OrderedDouble A) (zero : delta A h q = 0) :
    ∃ U ∈ 𝓝 q, Set.InjOn (delta A h) U := by
  obtain ⟨e,der⟩ := invertible_of_volume o w A h q zero (smooth q zero) nonzero
  exact delta_injOn_of_invertible o w A h q (smooth q zero) e der

end SurfaceConcordance.Raised
