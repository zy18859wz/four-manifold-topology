import SurfaceConcordance.ConcatSeam
import SurfaceConcordance.SpatialCount

/-! Additivity of the actual circle count. The target time of each track is
allowed to differ from the source time. The two spatial lifts need only agree
at the common surface. -/
noncomputable section
namespace SurfaceConcordance.Concat
open CircleCount SpatialCount Topology Set
variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]
  {F₀ F₁ F₂ : C(S,X)} (A : Track F₀ F₁) (B : Track F₁ F₂)
  (p : C(E,X)) (L R : C(S × I,E))
  (hL : ∀ z, p (L z) = (A.map z).1) (hR : ∀ z, p (R z) = (B.map z).1)
  (join : ∀ s, L (s,1) = R (s,0))

include hL hR in
theorem pasted_lift (z : S × I) : p (paste L R join z) = ((concat A B).map z).1 := by
  change p (paste L R join z) = (concatMap A B z).1
  rcases le_total z.2 mid with le|le
  · have e : timeMap low (timeMap unlow z) = z := Prod.ext rfl (low_unlow le)
    conv_lhs => rw [← e, paste_low]
    rw [map_on_low _ _ z le]
    exact hL _
  · have e : timeMap high (timeMap unhigh z) = z := Prod.ext rfl (high_unhigh le)
    conv_lhs => rw [← e,paste_high]
    rw [map_on_high _ _ z le]
    exact hR _

theorem pasted_lift_initial (s : S) : paste L R join (s,0) = L (s,0) := by
  have e : timeMap low (s,0) = (s,0) := by
    refine Prod.ext rfl ?_; apply Subtype.ext; change (0:ℝ)/2 = 0; norm_num
  exact (congrArg (paste L R join) e.symm).trans (paste_low _ _ _ _)

theorem pasted_lift_terminal (s : S) : paste L R join (s,1) = R (s,1) := by
  have e : timeMap high (s,1) = (s,1) := by
    refine Prod.ext rfl ?_; apply Subtype.ext; change ((1:ℝ)+1)/2 = 1; norm_num
  exact (congrArg (paste L R join) e.symm).trans (paste_high _ _ _ _)

variable [PathConnectedSpace E] (v : E) (hi : Function.Injective F₁)

theorem low_label (z : OrderedDouble A.map) :
    mapLabel p v (concat A B).map (paste L R join) (pasted_lift A B p L R hL hR join)
      (pairLow A B z) = mapLabel p v A.map L hL z := by
  unfold mapLabel
  change fiberPairLabel p v (paste L R join (timeMap low z.val.1))
    (paste L R join (timeMap low z.val.2)) _ = _
  simp only [paste_low]

theorem high_label (z : OrderedDouble B.map) :
    mapLabel p v (concat A B).map (paste L R join) (pasted_lift A B p L R hL hR join)
      (pairHigh A B z) = mapLabel p v B.map R hR z := by
  unfold mapLabel
  change fiberPairLabel p v (paste L R join (timeMap high z.val.1))
    (paste L R join (timeMap high z.val.2)) _ = _
  simp only [paste_high]

variable [T2Space S]

include hi in
theorem finite_concat
    [Finite (Crossed A.map (pointedSubgroup p v) (mapLabel p v A.map L hL))]
    [Finite (Crossed B.map (pointedSubgroup p v) (mapLabel p v B.map R hR))] :
    Finite (Crossed (concat A B).map (pointedSubgroup p v)
      (mapLabel p v (concat A B).map (paste L R join) (pasted_lift A B p L R hL hR join))) :=
  finite_split (left A B hi) (right A B hi) (partition A B hi) _ _ _
    (low_label A B p L R hL hR join v) (high_label A B p L R hL hR join v)

include hi in
theorem genericVector_concat
    [Finite (Crossed A.map (pointedSubgroup p v) (mapLabel p v A.map L hL))]
    [Finite (Crossed B.map (pointedSubgroup p v) (mapLabel p v B.map R hR))] :
    letI := finite_concat A B p L R hL hR join v hi
    genericVector (mapLabel p v (concat A B).map (paste L R join)
      (pasted_lift A B p L R hL hR join)) =
      genericVector (mapLabel p v A.map L hL) + genericVector (mapLabel p v B.map R hR) := by
  let _ := finite_concat A B p L R hL hR join v hi
  exact genericVector_split (left A B hi) (right A B hi) (partition A B hi) _ _ _
    (low_label A B p L R hL hR join v) (high_label A B p L R hL hR join v)

include hi in
theorem trackVector_concat [CompactSpace S] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different A.map L)] [LocallyConnectedSpace (Different B.map R)]
    [LocallyConnectedSpace (Different (concat A B).map (paste L R join))] :
    trackVector p v (concat A B) (paste L R join) (pasted_lift A B p L R hL hR join) hc =
      trackVector p v A L hL hc + trackVector p v B R hR hc := by
  let _ := finite_crossed p v A.map L hL hc
  let _ := finite_crossed p v B.map R hR hc
  exact genericVector_concat A B p L R hL hR join v hi

end SurfaceConcordance.Concat
