module

public import Brunnian.AppendixTube.Trim
public import Brunnian.AppendixTube.Junction

/-!
# Connectedness after cutting off the initial radial cylinder

For two closed pieces of a connected space, a connected seam forces
each piece to be connected. This applies with the terminal sphere of
the cylinder as seam.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix

section
variable {X : Type} [TopologicalSpace X] {A B u v : Set X}

private theorem seam_side (a : IsClosed A) (b : IsClosed B) (h : IsConnected (A ∪ B))
    (hu : IsClosed u) (hv : IsClosed v) (cover : A ⊆ u ∪ v) (d : Disjoint u v)
    (k : A ∩ B ⊆ u) : A ⊆ u ∨ A ⊆ v := by
  have c : A ∪ B ⊆ (u ∪ B) ∪ (v ∩ A) := by
    rintro x (hx|hx)
    · exact (cover hx).imp Or.inl fun e => ⟨e,hx⟩
    exact Or.inl (Or.inr hx)
  have p : Disjoint (u ∪ B) (v ∩ A) := by
    rw [disjoint_left]
    rintro x (e|e) ⟨f,g⟩
    · exact disjoint_left.mp d e f
    exact disjoint_left.mp d (k ⟨g,e⟩) f
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (a.union b)).mp h.2
      _ _ (hu.union b) (hv.inter a) c p with e|e
  · exact Or.inl fun _ m => (e (Or.inl m)).elim id (fun z => k ⟨m,z⟩)
  exact Or.inr fun _ m => (e (Or.inl m)).1

theorem connected_of_connected_seam (a : IsClosed A) (b : IsClosed B)
    (h : IsConnected (A ∪ B)) (s : IsConnected (A ∩ B)) : IsConnected A := by
  refine ⟨s.nonempty.mono inter_subset_left,
    (isPreconnected_iff_subset_of_fully_disjoint_closed a).mpr ?_⟩
  intro u v hu hv cover d
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (a.inter b)).mp s.2
      _ _ hu hv (inter_subset_left.trans cover) d with e|e
  · exact seam_side a b h hu hv cover d e
  exact (seam_side a b h hv hu (cover.trans (union_comm u v).le) d.symm e).symm

end

theorem connected_carrier {n : ℕ} (V : Seifert n) : IsConnected V.carrier :=
  let _ := V.topology
  let _ := V.charts
  V.connected.image V.f V.embedded.isEmbedding.continuous.continuousOn

namespace Tubes
variable {n m : ℕ} {L : Link n m} (T : Tubes L)

def piece (V : Fin m → Seifert n) (r : ℝ) (i : Fin m) : Set (S (n+2)) :=
  (V i).carrier ∩ T.smallExterior (fun _ => r)

theorem piece_compact (V : Fin m → Seifert n) (r : ℝ) (i : Fin m) :
    IsCompact (T.piece V r i) :=
  (compact_carrier (V i)).inter_right (T.smallExterior_closed _)

theorem piece_connected (hn : 1 ≤ n) {V : Fin m → Seifert n} {r : ℝ} (i : Fin m)
    (u : (V i).carrier = T.piece V r i ∪ T.initialRay i r)
    (s : T.piece V r i ∩ T.initialRay i r = T.edge i r) : IsConnected (T.piece V r i) := by
  apply connected_of_connected_seam (T.piece_compact V r i).isClosed (T.initialRay_closed i r)
  · rw [← u]
    exact connected_carrier _
  rw [s]
  exact T.edge_connected hn _ _

end Tubes
end Brunnian.AppendixTube
