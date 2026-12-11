import SurfaceConcordance.OrientedMonodromy

/-! The actual preferred-lift vector and the evaluation of the orientation
character on the finite family of circles at a given label. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set SignLine FamilyParity CircleCount
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X]
    {f g : C(S,X)} (A : Track f g) (base : S) {x : X} (b : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)
    (D : Coordinate (pointedSubgroup (coverFor base b).projection (coverFor base b).point))

/-- The coordinates are read through the inverse of the pointed subgroup
identification used to define q. The parametrizations cover every labelled
component and the sum evaluates the genuine unit-frame character. -/
theorem q_w1 :
    ∃ _fin : Fintype (LabelComponents (preferredSpatialLabel A base b) D),
      ∃ c : LabelComponents (preferredSpatialLabel A base b) D → C(Round,UnorderedDouble A.map),
        (∀ k, Function.Injective (c k)) ∧ (∀ k, range (c k) = componentSet k.val) ∧
        (coverFor base b).vectorEquiv.symm (q A base b fi gi reg) D = ∑ k, w1Circle (c k) := by
  let C := coverFor base b
  let L := initialPathLift A base b
  let lift := initialPathLift_projects A base b
  let d := preferredSpatialLabel A base b
  let _ := covered_hausdorff C.covering
  let _ := different_lc A L fi gi reg
  let _ : Finite (Crossed A.map (pointedSubgroup C.projection C.point) d) :=
    SpatialCount.finite_crossed C.projection C.point A.map L lift C.covering
  let _ : Finite (LabelComponents d D) :=
    finite_labelComponents C.projection C.point A.map L lift C.covering D
  letI fin := Fintype.ofFinite (LabelComponents d D)
  let circles := component_circle A C.projection C.point L lift C.covering fi gi reg D
  let c := FamilyParity.trace d D circles
  have inj (k) : Function.Injective (c k) := by
    intro u v h
    exact congrArg Prod.snd (trace_injective d D circles (a₁ := (k,u)) (a₂ := (k,v)) h)
  refine ⟨fin,c,inj,trace_range d D circles,?_⟩
  unfold q
  rw [AddEquiv.symm_apply_apply]
  exact coordinate_w1 d D circles c inj (trace_range d D circles)

variable [SecondCountableTopology S] [SecondCountableTopology X]
    (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)

include reg in
/-- Read the obstruction of the given homotopy on any generic representative
in its relative class, using the unit-frame character of the associated
real line on the unordered double locus. -/
theorem prescribed_w1 (H : f.Homotopy g) (rel : RelEnds (prescribedTrack H) A) :
    ∃ _fin : Fintype (LabelComponents (preferredSpatialLabel A base b) D),
      ∃ c : LabelComponents (preferredSpatialLabel A base b) D → C(Round,UnorderedDouble A.map),
        (∀ k, Function.Injective (c k)) ∧ (∀ k, range (c k) = componentSet k.val) ∧
        (coverFor base b).vectorEquiv.symm (continuousQ (prescribedTrack H)
          ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff eg.contMDiff base b) D =
            ∑ k, w1Circle (c k) := by
  rw [continuousQ_relEnds _ _ _ _ _ base b A rel, continuousQ_of_generic _ _ _ _ _ base b reg]
  exact q_w1 A base b ef.isEmbedding.injective eg.isEmbedding.injective reg D

end SurfaceConcordance.Geometric
