module

public import Brunnian.AppendixTube.Rank
public import Brunnian.AppendixTube.Sublevel
public import Brunnian.AppendixTube.Rescale

/-!
# Smooth exterior pieces and their smooth radial extensions

At half the common radius, each piece is itself a compact connected
orientable smooth Seifert manifold with the terminal sphere as its
boundary. Reattaching its radial product recovers the original smooth
spanning manifold. The same oriented extension and smooth embedding
are used in both descriptions.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Appendix Bouquet EdgeCover

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

theorem smooth_piece (ht : T.Smooth) (hn : 1 ≤ n) {V : Fin m → Seifert n}
    {r R : ℝ} (s : T.Reassembled V R) (hr : 0 < r) (h : r < R) (i : Fin m) :
    ∃ W : Seifert n, W.carrier = T.piece V r i ∧ W.boundary = T.edge i r := by
  have a := s.reduce hn hr h.le
  have k := h.trans_le s.small
  refine submanifold (V i) (T.stop_smooth ht i r) ?_ (a.piece_iff k i) (a.edge_iff k i)
    (a.compact i) (a.connected i) (s.regular ht hr h i)
  intro x hx
  rw [s.boundary] at hx
  exact T.stop_core i hr hx

theorem realized (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (ht : T.Smooth) (g : C(T.X,Rose m))
    (h : ∀ i, (g.comp (T.face i)).Homotopic ((Wedge.loop () i).comp ContinuousMap.snd)) :
    ∃ (V W : Fin m → Seifert n) (r : ℝ), T.Reassembled V r ∧
      (∀ i, (W i).carrier = T.piece V r i) ∧ (∀ i, (W i).boundary = T.edge i r) ∧
      (Pairwise fun i j => Disjoint (W i).carrier (W j).carrier) := by
  obtain ⟨V,R,s⟩ := T.rejoined sard level hn ht g h
  have hr := half_pos s.pos
  have hR := half_lt_self s.pos
  choose W a b using T.smooth_piece ht hn s hr hR
  refine ⟨V,W,R/2,s.reduce hn hr hR.le,a,b,?_⟩
  intro i j e
  rw [a,a]
  exact (s.disjoint e).mono inter_subset_left inter_subset_left

end Brunnian.AppendixTube.Tubes
