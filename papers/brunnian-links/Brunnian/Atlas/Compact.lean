module

public import Brunnian.Atlas.Coordinates
public import Brunnian.Partner.ConnectedCut

/-!
# A compact connected manifold admits the required realization

Path connectedness follows from local charts. A finite chart cover
supplies the countability hypothesis of the embedding theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set TopologicalSpace

variable {n : ℕ} {E : Type} [TopologicalSpace E] (A : Atlas n E)

include A

theorem locally_path : LocallyPathConnectedSpace E := by
  refine Branched.locally_path_of_chart (fun x => ?_)
  let _ := (A.model x).manifold.locallyPathConnected
  let _ := (A.chart x).open_target.locallyPathConnectedSpace
  exact ⟨_,(A.chart x).open_source,A.center x,
    (A.chart x).toHomeomorphSourceTarget.symm.locallyPathConnectedSpace⟩

theorem path [ConnectedSpace E] : PathConnectedSpace E := by
  let _ := A.locally_path
  exact PathConnectedSpace.of_locallyPathConnectedSpace

theorem countable [CompactSpace E] : SecondCountableTopology E := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (A.chart i).source)
    (fun i => (A.chart i).open_source) (fun x _ => mem_iUnion.mpr ⟨x,A.center x⟩)
  let U (i : s) := (A.chart i).source
  let _ : ∀ i, SecondCountableTopology (U i) :=
    fun i => (A.chart i).toHomeomorphSourceTarget.isInducing.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := U)
    (fun i => (A.chart i).open_source) (eq_univ_of_forall (fun x => ?_))
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

theorem compact_realization [T2Space E] [CompactSpace E] [ConnectedSpace E]
    (W : Whitney) (hn : n ≤ 4) : Nonempty (Realization A) := by
  let _ := A.countable
  let _ := A.path
  exact Realization.exists_of_whitney W hn A

end Brunnian.Classifying.Atlas
