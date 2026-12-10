import EmbeddedSurfaces.Geometry.RimExterior
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Connectedness in the actual outside and inside pieces. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

/-- In a connected space covered by two open sets, a connected overlap forces
each member to be connected. A component disjoint from the overlap would
separate the entire space. -/
theorem connected_of_open_cover {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (hE : IsConnected (U ∩ V)) : IsConnected U := by
  refine ⟨hE.nonempty.mono inter_subset_left, ?_⟩
  intro a b ha hb hab hUa hUb
  by_contra hn
  let P := U ∩ a
  let Q := U ∩ b
  have hp : IsOpen P := hU.inter ha
  have hq : IsOpen Q := hU.inter hb
  have hd : Disjoint P Q := Set.disjoint_left.mpr fun x hx hy => hn ⟨x, hx.1, hx.2, hy.2⟩
  have hUV (y : Y) : y ∈ U ∨ y ∈ V := by
    change y ∈ U ∪ V
    rw [hc]; exact mem_univ _
  have hepq : U ∩ V ⊆ P ∪ Q := by
    intro x hx
    exact (hab hx.1).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)
  have separate {P' Q' : Set Y} (hP : IsOpen P') (hQ : IsOpen Q')
      (d : Disjoint P' Q') (hQsub : Q' ⊆ U) (hUn : U ⊆ P' ∪ Q')
      (np : P'.Nonempty) (nq : Q'.Nonempty) (hh : U ∩ V ⊆ P') : False := by
    have cover : (univ : Set Y) ⊆ (P' ∪ V) ∪ Q' := by
      intro x _
      rcases hUV x with hx | hx
      · exact (hUn hx).elim (fun h => Or.inl (Or.inl h)) Or.inr
      · exact Or.inl (Or.inr hx)
    obtain ⟨x, _, h₁, h₂⟩ := isPreconnected_univ _ _ (hP.union hV) hQ cover
      (by simpa using np.mono (subset_union_left (t := V))) (by simpa using nq)
    apply Set.disjoint_left.mp d _ h₂
    exact h₁.elim id (fun hx => hh ⟨hQsub h₂, hx⟩)
  have hu : U ⊆ P ∪ Q := fun x hx => (hab hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  rcases hE.isPreconnected.subset_or_subset hp hq hd hepq with he | he
  · exact separate hp hq hd inter_subset_left hu hUa hUb he
  · exact separate hq hp hd.symm inter_subset_left (union_comm P Q ▸ hu) hUb hUa he

namespace Coordinates
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) (k : LongArc) (R : ℝ)

theorem inside_pathConnected [PathConnectedSpace ((range k.arc)ᶜ : Set Slice)] :
    PathConnectedSpace (c.inside k) := (c.insideHomeomorph k).pathConnectedSpace

theorem overlap_pathConnected (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R)
    [PathConnectedSpace {b : Slice // b.2 ≠ 0 ∧ R < ‖b‖}] :
    PathConnectedSpace ↥(c.outside k R ∩ c.inside k) :=
  (c.overlapHomeomorph k R hR hk).pathConnectedSpace

/-- The old complement is an open subset of the ambient manifold. Path
connectedness of its outside part follows from connectedness of the whole old
complement and the overlap, using the actual old open cover. -/
theorem oldOutside_pathConnected [ConnectedSpace (OpenComplement F.parametrization)]
    [ConnectedSpace ↥(c.outside straightArc R ∩ c.inside straightArc)] :
    PathConnectedSpace (c.outside straightArc R) := by
  letI : ConnectedSpace (OpenComplement (c.replaceMap straightArc)) := by
    rw [c.straight_replacement]; infer_instance
  letI : LocallyPathConnectedSpace X.carrier := ChartedSpace.locallyPathConnectedSpace (Euclid 4) X.carrier
  have hopen : IsOpen (range (c.replaceMap straightArc))ᶜ :=
    (((c.replace_isSmoothEmbedding straightArc).contMDiff.continuous.isClosedEmbedding
      (c.replace_injective straightArc)).isClosed_range).isOpen_compl
  letI : LocallyPathConnectedSpace (OpenComplement (c.replaceMap straightArc)) :=
    hopen.locallyPathConnectedSpace
  letI := (c.outside_open straightArc R).locallyPathConnectedSpace
  letI : ConnectedSpace (c.outside straightArc R) := isConnected_iff_connectedSpace.mp
    (connected_of_open_cover (c.outside_open straightArc R) (c.inside_open straightArc)
      (c.cover straightArc R) (isConnected_iff_connectedSpace.mpr inferInstance))
  exact PathConnectedSpace.of_locallyPathConnectedSpace

theorem outside_pathConnected (hR : 1 ≤ R) (hk : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ R)
    [ConnectedSpace (OpenComplement F.parametrization)]
    [ConnectedSpace ↥(c.outside straightArc R ∩ c.inside straightArc)] :
    PathConnectedSpace (c.outside k R) := by
  letI := c.oldOutside_pathConnected R
  exact (c.outsideHomeomorph k R hR hk).symm.pathConnectedSpace

end Coordinates
end EmbeddedSurfaces.Geometry.Rim
