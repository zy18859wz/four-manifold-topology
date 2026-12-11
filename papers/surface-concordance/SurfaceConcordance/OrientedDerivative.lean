import SurfaceConcordance.OrientedFrame

/-! Apply the chain rule along a regular coincidence circle in the product
charts. The height slope is computed from the actual added height. -/
noncomputable section
namespace SurfaceConcordance.OrientedCurve
open Geometric Raised HeightSigns HeightCrossings Set Topology Filter
open scoped Manifold ContDiff
set_option maxRecDepth 4096
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I)) (h : C(S × I,ℝ))

theorem normal_difference (q : OrderedDouble A) (i : Fin 5) :
    normal o w (A ∘ Prod.fst) (A ∘ Prod.snd) q.val i =
      fun v => differenceAt o w A h q v (timeHeightSwap i.castSucc) := by
  funext v
  fin_cases i <;> rfl

theorem normal_top (q : OrderedDouble A) (D : PairCoord →L[ℝ] CommonSpace)
    (der : HasFDerivAt (differenceAt o w A h q) D (pairCoordinates o A q q))
    (F : Six) (frame : ∀ i : Fin 5, ∀ j : Fin 6,
      fderiv ℝ (normal o w (A ∘ Prod.fst) (A ∘ Prod.snd) q.val i) (coords o q.val q.val)
        (column F j) = if i.castSucc = j then 1 else 0) :
    ∀ i : Fin 5, ∀ j : Fin 6, D (column F j) (timeHeightSwap i.castSucc) =
      if i.castSucc = j then 1 else 0 := by
  intro i j
  have e := frame i j
  rw [normal_difference o w A h q i] at e
  change fderiv ℝ _ (pairCoordinates o A q q) _ = _ at e
  rw [(hasFDerivAt_pi'.mp der _).fderiv] at e
  exact e

theorem slope_formula (l : C(I,OrderedDouble A)) (t : I)
    (D : PairCoord →L[ℝ] CommonSpace)
    (der : HasFDerivAt (differenceAt o w A h (l t)) D (pairCoordinates o A (l t) (l t)))
    (v : PairCoord)
    (velocity : HasDerivAt (fun s : ℝ => pairCoordinates o A (l t) (l (projIcc 0 1 zero_le_one s)))
      v t) :
    HasDerivAt (HeightCrossings.extend (along A h l)) (D v 4) t := by
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have ep : p t = t := by simp [p]
  have eq : pairCoordinates o A (l t) (l t) = pairCoordinates o A (l t) (l (p t)) := by rw [ep]
  have dd := (hasFDerivAt_pi'.mp der 4).comp_hasDerivAt_of_eq _ velocity eq
  refine dd.congr_of_eventuallyEq ?_
  have cp : Continuous p := continuous_projIcc
  have tend : Tendsto (fun s : ℝ => l (p s)) (𝓝 (t : ℝ)) (𝓝 (l t)) := by
    simpa only [ContinuousAt,Function.comp_def,ep] using (l.continuous.comp cp).continuousAt (x := (t : ℝ))
  filter_upwards [tend (sameCharts_mem o A (l t))] with s hs
  change delta A h (l (p s)) = differenceAt o w A h (l t) (pairCoordinates o A (l t) (l (p s))) 4
  rw [difference_on_curve o w A h (l t) (l (p s)) hs]
  simp

abbrev GoodVelocity (l : C(I,OrderedDouble A)) (t : I) :=
  Positive o w (A ∘ Prod.fst) (A ∘ Prod.snd) (U := {p : Param S | p.1 ≠ p.2}) l t

theorem slope_in_frame [T2Space S] (l : C(I,OrderedDouble A)) (t : Roots (along A h l))
    (pos : GoodVelocity o w A l t.val)
    (smooth : ContDiffAt ℝ 1 (differenceAt o w A h (l t.val))
      (pairCoordinates o A (l t.val) (l t.val)))
    (trans : frameVolume (doubleMatrix o w A h (raisedRoot A h l t)) ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (HeightCrossings.extend (along A h l)) d t.val ∧
      ∃ (M F : Six) (b : Matrix (Fin 1) (Fin 5) ℝ),
        doubleMatrix o w A h (raisedRoot A h l t) = sheetMatrix M ∧
        0 < frameVolume F ∧ M * F = adapted b d := by
  obtain ⟨F,hF,vel,frame⟩ := pos
  let D := fderiv ℝ (differenceAt o w A h (l t.val)) (pairCoordinates o A (l t.val) (l t.val))
  have der : HasFDerivAt (differenceAt o w A h (l t.val)) D (pairCoordinates o A (l t.val) (l t.val)) :=
    (smooth.differentiableAt one_ne_zero).hasFDerivAt
  have eq : doubleMatrix o w A h (raisedRoot A h l t) = sheetMatrix (normalMatrix D) := by
    refine (doubleMatrix_eq o w A h _ D ?_).trans (normal_to_sheets D)
    dsimp only
    rw [raisedRoot_proj]
    exact der
  obtain ⟨b,mat⟩ := adapted_matrix D F (normal_top o w A h (l t.val) D der F frame)
  rw [eq] at trans
  exact ⟨_,slope_ne_zero D F b _ trans hF mat,slope_formula o w A h l t.val D der _ vel,
    normalMatrix D,F,b,eq,hF,mat⟩

end SurfaceConcordance.OrientedCurve
