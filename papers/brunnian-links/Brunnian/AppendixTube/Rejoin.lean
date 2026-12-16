module

public import Brunnian.AppendixTube.Uniform
public import Brunnian.AppendixTube.Connected

/-!
# Splitting and reattaching the Seifert manifolds at one common radius

The ambient Seifert manifolds are compact, connected, orientable and
smooth, with the given components as their boundaries. Each splits
into a compact connected part in the smaller exterior and its radial
cylinder, meeting exactly along the terminal sphere of that cylinder.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Appendix Bouquet EdgeCover

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

structure Reassembled (V : Fin m → Seifert n) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/2
  disjoint : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier
  boundary : ∀ i, (V i).boundary = L.component i
  intersection : ∀ i, (V i).carrier ∩ T.smallTube i r = T.initialRay i r
  away : ∀ i j, j ≠ i → Disjoint (V j).carrier (T.smallTube i r)
  compact : ∀ i, IsCompact (T.piece V r i)
  connected : ∀ i, IsConnected (T.piece V r i)
  split : ∀ i, (V i).carrier = T.piece V r i ∪ T.initialRay i r
  seam : ∀ i, T.piece V r i ∩ T.initialRay i r = T.edge i r

theorem rejoined (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (ht : T.Smooth) (g : C(T.X,Rose m))
    (h : ∀ i, (g.comp (T.face i)).Homotopic ((Wedge.loop () i).comp ContinuousMap.snd)) :
    ∃ (V : Fin m → Seifert n) (r : ℝ), T.Reassembled V r := by
  obtain ⟨V,r,p,l,d,b,e⟩ := T.uniform_attachment sard level hn ht g h
  have u (i : Fin m) : (V i).carrier = T.piece V r i ∪ T.initialRay i r :=
    T.rejoin (r := fun _ => r) (e i).1 (fun j a => (e j).2 i a.symm)
  have s (i : Fin m) : T.piece V r i ∩ T.initialRay i r = T.edge i r :=
    T.seam (r := fun _ => r) p.le (l.trans (by norm_num)) (e i).1
  exact ⟨V,r,p,l,d,b,fun i => (e i).1,fun i => (e i).2,T.piece_compact V r,
    fun i => T.piece_connected hn i (u i) (s i),u,s⟩

theorem Reassembled.boundaryLink {T : Tubes L} {V : Fin m → Seifert n} {r : ℝ}
    (h : T.Reassembled V r) : L.IsBoundaryLink :=
  ⟨V,h.disjoint,h.boundary⟩

end Brunnian.AppendixTube.Tubes
