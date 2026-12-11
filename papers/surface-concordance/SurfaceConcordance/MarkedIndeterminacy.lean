import SurfaceConcordance.MarkedValues
import SurfaceConcordance.MappingTheta
import SurfaceConcordance.ContinuousVanishing
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [T2Space S] [T2Space X]
  [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S] {f g : C(S,X)}
  {v : S} {x : X} {b : Path x (f v)} (C : SubgroupCover x (surfaceImage f v b))
  (fi : Function.Injective f) (gi : Function.Injective g)
  (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)

/-- The homomorphism from the genuine based compact-open mapping space.
Additive notation on its domain does not assert commutativity. -/
def theta : Additive (FundamentalGroup C(S,C.Total) (C.preferred f v b)) →+
    ObstructionVector (surfaceImage f v b) :=
  C.vectorEquiv.toAddMonoidHom.comp
    (thetaLift C.projection C.point C.covering (C.preferred f v b) (C.preferred_spec f v b).2.1 fi sf)

def indeterminacy := (theta C fi sf).range

theorem indeterminacy_eq_returning : indeterminacy C fi sf = returningValues C fi sf := by
  let th := thetaLift C.projection C.point C.covering (C.preferred f v b) (C.preferred_spec f v b).2.1 fi sf
  have mem := mem_range_thetaLift_iff C.projection C.point C.covering (C.preferred f v b)
    (C.preferred_spec f v b).2.1 fi sf
  ext w
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨A,ha,e⟩ := (mem (th k)).mp ⟨k,rfl⟩
    exact ⟨A,ha,congrArg C.vectorEquiv e⟩
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨k,hk⟩ := (mem _).mpr ⟨A,ha,rfl⟩
    exact ⟨k,congrArg C.vectorEquiv hk⟩

/-- Proposition 2.10. All values are realized by actual marked continuous
tracks, and R is defined independently as the image of the loop homomorphism. -/
theorem marked_indeterminacy (m : EndMark f g v b C) (A : Track f g) (ha : m.IsMarked A) :
    {w | ∃ B : Track f g, m.IsMarked B ∧ markedValue C fi gi sf sg B = w} =
      {w | ∃ r ∈ indeterminacy C fi sf, w = markedValue C fi gi sf sg A + r} := by
  rw [indeterminacy_eq_returning]
  exact marked_values_eq C fi gi sf sg m A ha

/-- Definition 2.11, with the quotient by the actual image of theta. -/
def markedObstruction (m : EndMark f g v b C) :
    ObstructionVector (surfaceImage f v b) ⧸ indeterminacy C fi sf :=
  QuotientAddGroup.mk (markedValue C fi gi sf sg m.exists_marked.choose)

theorem markedObstruction_eq (m : EndMark f g v b C) (A : Track f g) (ha : m.IsMarked A) :
    markedObstruction C fi gi sf sg m = QuotientAddGroup.mk (markedValue C fi gi sf sg A) := by
  unfold markedObstruction
  rw [indeterminacy_eq_returning]
  exact markedClass_eq C fi gi sf sg m A ha

theorem markedObstruction_zero_iff (m : EndMark f g v b C) :
    markedObstruction C fi gi sf sg m = 0 ↔ ∃ B : Track f g, m.IsMarked B ∧ markedValue C fi gi sf sg B = 0 := by
  unfold markedObstruction
  rw [indeterminacy_eq_returning]
  exact markedClass_zero_iff C fi gi sf sg m

theorem markedObstruction_zero_of_embedded (m : EndMark f g v b C) (A : Track f g)
    (ha : m.IsMarked A) (emb : Function.Injective A.map) :
    markedObstruction C fi gi sf sg m = 0 := by
  apply (markedObstruction_zero_iff C fi gi sf sg m).mpr
  refine ⟨A,ha,?_⟩
  exact (congrArg C.vectorEquiv (continuousQLift_zero_embedded A C.projection C.point C.covering
    (C.preferred f v b) (C.preferred_spec f v b).2.1 fi gi sf sg emb)).trans C.vectorEquiv.map_zero
end SurfaceConcordance.Geometric
