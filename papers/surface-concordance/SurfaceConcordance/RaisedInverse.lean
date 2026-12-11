import SurfaceConcordance.RaisedSigns
import SurfaceConcordance.RaisedFinite
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The inverse function theorem applied to the two actual sheets in a
common target chart. On the original ordered double curve the coordinate
difference only has a height component. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Geometric Set Topology Filter
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I)) (h : C(S × I,ℝ))

def coordinatesFrom (p r : S × I) : Fin 3 → ℝ :=
  Fin.lastCases (r.2:ℝ) (fun j => positiveChart o p.1 r.1 j)

theorem sourcePoint_coordinatesFrom (p r : S × I) (inside : r.1 ∈ (positiveChart o p.1).source) :
    sourcePoint o p (coordinatesFrom o p r) = r := by
  apply Prod.ext
  · change (positiveChart o p.1).symm _ = r.1
    convert (positiveChart o p.1).left_inv inside using 2
    ext j
    simp [coordinatesFrom]
  · change Set.projIcc 0 1 zero_le_one (r.2 : ℝ) = r.2
    simp

theorem continuousAt_coordinatesFrom (p : S × I) : ContinuousAt (coordinatesFrom o p) p := by
  apply continuousAt_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last => exact (continuous_subtype_val.comp (continuous_snd (X:=S))).continuousAt (x:=p)
  | cast j =>
    simp only [coordinatesFrom,Fin.lastCases_castSucc]
    exact (PiLp.continuous_apply 2 _ j).continuousAt.comp
      (((positiveChart o p.1).continuousAt (positiveChart_spec o p.1).2).comp continuous_fst.continuousAt)

abbrev PairCoord := (Fin 3 → ℝ) × (Fin 3 → ℝ)

def pairCoordinates (q r : OrderedDouble A) : PairCoord :=
  (coordinatesFrom o q.val.1 r.val.1,coordinatesFrom o q.val.2 r.val.2)

def differenceAt (q : OrderedDouble A) (u : PairCoord) : Fin 6 → ℝ :=
  raisedCoord w A h (A q.val.1).1 (sourcePoint o q.val.1 u.1) -
  raisedCoord w A h (A q.val.1).1 (sourcePoint o q.val.2 u.2)

def sameCharts (q : OrderedDouble A) : Set (OrderedDouble A) :=
  {r | r.val.1.1 ∈ (positiveChart o q.val.1.1).source ∧ r.val.2.1 ∈ (positiveChart o q.val.2.1).source}

theorem sameCharts_mem (q : OrderedDouble A) : sameCharts o A q ∈ 𝓝 q := by
  have c₁ : Continuous (fun r : OrderedDouble A => r.val.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have c₂ : Continuous (fun r : OrderedDouble A => r.val.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  exact inter_mem ((positiveChart o q.val.1.1).open_source.preimage c₁ |>.mem_nhds (positiveChart_spec o _).2)
    ((positiveChart o q.val.2.1).open_source.preimage c₂ |>.mem_nhds (positiveChart_spec o _).2)

theorem pairCoordinates_inj (q : OrderedDouble A) : InjOn (pairCoordinates o A q) (sameCharts o A q) := by
  intro r hr s hs e
  apply Subtype.ext
  exact Prod.ext ((sourcePoint_coordinatesFrom o _ _ hr.1).symm.trans ((congrArg (sourcePoint o _) (congrArg Prod.fst e)).trans
    (sourcePoint_coordinatesFrom o _ _ hs.1))) ((sourcePoint_coordinatesFrom o _ _ hr.2).symm.trans
    ((congrArg (sourcePoint o _) (congrArg Prod.snd e)).trans (sourcePoint_coordinatesFrom o _ _ hs.2)))

theorem difference_on_curve (q r : OrderedDouble A) (hr : r ∈ sameCharts o A q) :
    differenceAt o w A h q (pairCoordinates o A q r) = Pi.single 4 (delta A h r) := by
  unfold differenceAt pairCoordinates
  rw [sourcePoint_coordinatesFrom o _ _ hr.1,sourcePoint_coordinatesFrom o _ _ hr.2]
  have e := r.property.2
  ext i
  fin_cases i <;> simp [raisedCoord,Pi.single_apply,delta,e] <;> first | exact sub_self _ | rfl

/-- If the full six-dimensional sheet-difference map has invertible
differential in these charts, the actual height difference is one-to-one
on a neighbourhood in the ordered double locus. -/
theorem delta_injOn_of_invertible (q : OrderedDouble A)
    (smooth : ContDiffAt ℝ 1 (differenceAt o w A h q) (pairCoordinates o A q q))
    (e : PairCoord ≃L[ℝ] (Fin 6 → ℝ))
    (der : HasFDerivAt (differenceAt o w A h q) (e : PairCoord →L[ℝ] (Fin 6 → ℝ)) (pairCoordinates o A q q)) :
    ∃ U ∈ 𝓝 q, InjOn (delta A h) U := by
  let g := smooth.toOpenPartialHomeomorph _ der one_ne_zero
  have inside : pairCoordinates o A q q ∈ g.source := smooth.mem_toOpenPartialHomeomorph_source der one_ne_zero
  have cont : ContinuousAt (pairCoordinates o A q) q :=
    ((continuousAt_coordinatesFrom o _).comp (continuous_fst.comp continuous_subtype_val).continuousAt).prodMk
      ((continuousAt_coordinatesFrom o _).comp (continuous_snd.comp continuous_subtype_val).continuousAt)
  refine ⟨sameCharts o A q ∩ pairCoordinates o A q ⁻¹' g.source,
    inter_mem (sameCharts_mem o A q) (cont.preimage_mem_nhds (g.open_source.mem_nhds inside)),?_⟩
  intro r hr s hs eq
  exact pairCoordinates_inj o A q hr.1 hs.1 (g.injOn hr.2 hs.2
    ((difference_on_curve o w A h q r hr.1).trans ((congrArg (Pi.single 4) eq).trans
      (difference_on_curve o w A h q s hs.1).symm)))
section Finiteness
variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] (B : C(M,Y × I)) (l : C(M,ℝ))

theorem simple_discrete (simple : ∀ q, delta B l q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta B l) U) :
    IsDiscrete (zeroes B l) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  obtain ⟨U,mem,inj⟩ := simple q hq
  obtain ⟨O,sub,op,hO⟩ := mem_nhds_iff.mp mem
  refine ⟨O,op,Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.mpr ⟨hO,hq⟩)⟩
  exact inj (sub hr.1) (sub hO) ((show delta B l r = 0 from hr.2).trans (show delta B l q = 0 from hq).symm)

theorem simple_finite [CompactSpace M] [T2Space Y] (s : Small l) (loc : IsLocallyInjective (map B l))
    (simple : ∀ q, delta B l q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta B l) U) :
    Finite (UnorderedDouble (map B l)) :=
  (finite_zeroes B l s loc (simple_discrete B l simple)).2.1
end Finiteness
end SurfaceConcordance.Raised
