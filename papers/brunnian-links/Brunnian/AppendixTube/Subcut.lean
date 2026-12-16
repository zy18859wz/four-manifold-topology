module

public import Brunnian.AppendixTube.Rejoin
public import Brunnian.AppendixTube.Stop

/-!
# Moving the cut into the radial band

Any smaller positive radius can be used. In this smaller exterior the
piece and its seam are exactly the sublevel and the zero level of the
radial cutoff restricted to the corresponding Seifert manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes.Reassembled
open Set Function Topology Filter Appendix unitInterval

variable {n m : ℕ} {L : Link n m} {T : Tubes L} {V : Fin m → Seifert n} {r R : ℝ}

theorem reduce (s : T.Reassembled V R) (hn : 1 ≤ n) (hr : 0 < r) (h : r ≤ R) :
    T.Reassembled V r := by
  have a (i : Fin m) := T.initialRay_smaller i h (s.intersection i)
  have d (i j : Fin m) (e : j ≠ i) :=
    (s.away i j e).mono_right (T.smallTube_mono i h)
  have u (i : Fin m) : (V i).carrier = T.piece V r i ∪ T.initialRay i r :=
    T.rejoin (r := fun _ => r) (a i) (fun j e => d j i e.symm)
  have t (i : Fin m) : T.piece V r i ∩ T.initialRay i r = T.edge i r :=
    T.seam (r := fun _ => r) hr.le (h.trans (s.small.trans (by norm_num))) (a i)
  exact ⟨hr,h.trans s.small,s.disjoint,s.boundary,a,d,T.piece_compact V r,
    fun i => T.piece_connected hn i (u i) (t i),u,t⟩

theorem piece_iff (s : T.Reassembled V r) (hs : r < 1/2) (i : Fin m)
    (y : S (n+2)) :
    y ∈ T.piece V r i ↔ y ∈ (V i).carrier ∧ T.stop i r y ≤ 0 := by
  rw [T.stop_nonpos i s.pos hs]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun c => b (mem_iUnion.mpr ⟨i,c⟩)⟩
  rintro ⟨a,b⟩
  refine ⟨a,?_⟩
  intro k
  obtain ⟨j,hj⟩ := mem_iUnion.mp k
  by_cases e : i = j
  · subst j
    exact b hj
  exact disjoint_left.mp (s.away j i e) a (T.smallOpen_sub j r hj)

theorem edge_iff (s : T.Reassembled V r) (hs : r < 1/2) (i : Fin m)
    (y : S (n+2)) :
    y ∈ T.edge i r ↔ y ∈ (V i).carrier ∧ T.stop i r y = 0 := by
  constructor
  · intro k
    refine ⟨((s.seam i).ge k).1.1,(T.stop_zero i s.pos hs y).mpr ?_⟩
    obtain ⟨u,e⟩ := k
    refine ⟨(u,r • minus.val),e,?_⟩
    change ‖r • minus.val‖ = _
    rw [norm_smul,Real.norm_of_nonneg s.pos.le,Circle.norm_coe,mul_one]
  rintro ⟨a,b⟩
  have l := (s.piece_iff hs i y).mpr ⟨a,b.le⟩
  obtain ⟨p,e,hp⟩ := (T.stop_zero i s.pos hs y).mp b
  exact (s.seam i).le ⟨l,(s.intersection i).le
    ⟨a,p,⟨mem_univ _,mem_closedBall_zero_iff.mpr hp.le⟩,e⟩⟩

theorem radial_mem (s : T.Reassembled V R) (i : Fin m) (u : S n) {t : ℝ}
    (ht : 0 ≤ t) (h : t ≤ R) : T.map i (u,t • minus.val) ∈ (V i).carrier := by
  let v : I := ⟨t,ht,h.trans (s.small.trans (by norm_num))⟩
  exact ((s.intersection i).ge ⟨(u,v),h,rfl⟩).1

end Brunnian.AppendixTube.Tubes.Reassembled
