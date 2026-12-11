import SurfaceConcordance.SumVertex
import SurfaceConcordance.SumTree
import SurfaceConcordance.SumLimit

/-! Actual tree of open vertex spaces in the universal cover and its
directed exhaustion by finite subtrees. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Set Topology SimpleGraph Geometric
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {L X : Type u} [TopologicalSpace X] (R : L → Set X)

abbrev Stage := {t : Finset L // ((nerve R).induce (t : Set L)).IsTree}
def region (t : Stage R) := ⋃ i ∈ t.val, R i

theorem stage_mono : Monotone (region R) := by
  intro a b h z hz
  obtain ⟨i,hi,zi⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨i,h hi,zi⟩

theorem extend_stage (tree : (nerve R).IsTree) (t : Finset L) :
    ∃ s : Stage R, t ⊆ s.val := by
  classical
  obtain ⟨l⟩ := tree.connected.nonempty
  obtain ⟨s,le,conn⟩ := extend_finset_to_connected tree.connected.preconnected
    (Finset.insert_nonempty l t)
  exact ⟨⟨s,conn,tree.isAcyclic.induce _⟩,Finset.Subset.trans (Finset.subset_insert _ _) le⟩

theorem stage_directed (tree : (nerve R).IsTree) (t s : Stage R) :
    ∃ r : Stage R, t ≤ r ∧ s ≤ r := by
  classical
  obtain ⟨r,h⟩ := extend_stage R tree (t.val ∪ s.val)
  exact ⟨r,Finset.Subset.trans Finset.subset_union_left h,
    Finset.Subset.trans Finset.subset_union_right h⟩

theorem stage_exhaust (tree : (nerve R).IsTree) (op : ∀ i, IsOpen (R i))
    (cov : (⋃ i, R i) = univ) (K : Set X) (c : IsCompact K) :
    ∃ r : Stage R, K ⊆ region R r := by
  obtain ⟨t,h⟩ := c.elim_finite_subcover R op (by rw [cov]; exact subset_univ _)
  obtain ⟨r,g⟩ := extend_stage R tree t
  refine ⟨r,fun z hz => ?_⟩
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (h hz)
  exact mem_iUnion₂.mpr ⟨i,g hi,hz⟩

theorem subtree_colimit (tree : (nerve R).IsTree) (op : ∀ i, IsOpen (R i))
    (cov : (⋃ i, R i) = univ) : ColimitH₂ (region R) (stage_mono R) :=
  direct_limit _ (stage_directed R tree) (stage_mono R) (stage_exhaust R tree op cov)

end

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (D : Decomposition W w Z z P p Old) (C : SubgroupCover w ⊥)

abbrev Piece.Label (A : Piece W w) := FundamentalGroup W w ⧸ A.K
abbrev Decomposition.New := Σ i, (D.side i).Label
abbrev Decomposition.Vertices := D.old.Label ⊕ D.New

theorem Piece.partition_exists [LocallyPathConnectedSpace W] [PathConnectedSpace W]
    (A : Piece W w) (inj : Function.Injective A.hom) :
    ∃ j : A.Label → C(A.cover.Total,C.Total), Partition (A.lifted C) j := by
  obtain ⟨d⟩ := External.universal_deck C
  obtain ⟨t⟩ := External.universal_deck A.cover
  obtain ⟨j,op,over,_,eqv⟩ := External.open_cover_lift A inj d t
  exact ⟨_,sheet_partition d A t j op over eqv⟩

/-- The index sets are the actual cosets of the inclusion images.
The two partitions by ranges of open embeddings realize every vertex
space as the universal cover of the corresponding punctured piece.
All nonempty intersections across the two colours are connected, so no
parallel edges are being suppressed by the simple incidence graph. -/
theorem Decomposition.tree_cover [LocallyPathConnectedSpace W] [PathConnectedSpace W] :
    ∃ (a : D.old.Label → C(D.old.cover.Total,C.Total))
      (b : ∀ i, (D.side i).Label → C((D.side i).cover.Total,C.Total)),
      Partition (D.old.lifted C) a ∧ (∀ i, Partition ((D.side i).lifted C) (b i)) ∧
      let U := fun r => range (a r)
      let V := fun r : D.New => range (b r.1 r.2)
      let R := patches U V
      (∀ r s, IsPreconnected (U r ∩ V s)) ∧
      (∀ r, IsOpen (R r)) ∧ (⋃ i, R i) = univ ∧
      (nerve R).IsTree ∧ (∀ i j : Stage R, ∃ k, i ≤ k ∧ j ≤ k) ∧
      (∀ K, IsCompact K → ∃ s : Stage R, K ⊆ region R s) ∧
      ColimitH₂ (region R) (stage_mono R) := by
  obtain ⟨a,A⟩ := Piece.partition_exists C D.old D.inj_old
  choose b B using fun i => Piece.partition_exists C (D.side i) (D.inj_side i)
  refine ⟨a,b,A,B,?_⟩
  let U := fun r => range (a r)
  let V := fun r : D.New => range (b r.1 r.2)
  let R := patches U V
  have E := Partition.join B (D.disjoint_above C)
  have opU : ∀ i, IsOpen (U i) := fun i => (A.1 i).isOpen_range
  have opV : ∀ i, IsOpen (V i) := fun i => (E.1 i).isOpen_range
  have pcU : ∀ i, IsPathConnected (U i) := fun i => isPathConnected_range (A.1 i).continuous
  have pcV : ∀ i, IsPathConnected (V i) := fun i => isPathConnected_range (E.1 i).continuous
  have op : ∀ r, IsOpen (R r) := by rintro (i|j); exact opU i; exact opV j
  have cov : (⋃ i, U i) ∪ (⋃ j, V j) = univ := by
    change (⋃ i, range (a i)) ∪ (⋃ r : D.New, range (b r.1 r.2)) = univ
    rw [A.2.2,E.2.2]
    unfold Piece.lifted
    rw [← preimage_iUnion,← preimage_union,D.cover,preimage_univ]
  have all : (⋃ i, R i) = univ := patches_cover U V cov
  have triv := universal_group_trivial C
  have tree := tree_two_colors U V _ triv opU opV A.2.1 E.2.1 pcU pcV cov
  exact ⟨cross_preconnected U V _ triv opU opV A.2.1 E.2.1 pcU pcV cov,op,all,tree,
    stage_directed R tree,stage_exhaust R tree op all,subtree_colimit R tree op all⟩

end SurfaceConcordance.Sum
