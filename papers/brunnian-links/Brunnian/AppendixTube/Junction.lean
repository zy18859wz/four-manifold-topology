module

public import Brunnian.AppendixTube.SmallTube
public import Brunnian.Appendix.Seifert

/-!
# Isolating the attached radial cylinder

Compact disjoint Seifert manifolds can be separated from a whole
component at once. Combining this separation with a negative-level
description near the boundary gives exact radial intersections on
a smaller system of closed tubes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix

variable {n m : ℕ} {L : Link n m}

theorem compact_carrier (V : Seifert n) : IsCompact V.carrier :=
  let _ := V.topology
  let _ := V.charts
  V.compact.image V.embedded.isEmbedding.continuous

theorem boundary_sub (V : Seifert n) : V.boundary ⊆ V.carrier :=
  image_mono (fun _ h => le_of_eq h)

theorem isolate {V : Fin m → Seifert n}
    (d : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier)
    (b : ∀ i, (V i).boundary = L.component i)
    {i : Fin m} {x : S (n+2)} (a : x ∈ L.component i) :
    ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y ∉ (V j).carrier := by
  rw [← b] at a
  have p := boundary_sub (V i) a
  refine eventually_all.mpr fun j => ?_
  by_cases h : j = i
  · exact Eventually.of_forall fun _ v => (v h).elim
  have e : x ∈ (V j).carrierᶜ := fun q => disjoint_left.mp (d h) q p
  filter_upwards [(compact_carrier (V j)).isClosed.isOpen_compl.mem_nhds e] with y hy
  exact fun _ => hy

namespace Tubes
variable (T : Tubes L)

theorem junction {V : Fin m → Seifert n}
    (d : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier)
    (b : ∀ i, (V i).boundary = L.component i)
    (i : Fin m) {F : S (n+2) → ℂ}
    (f : ∀ u w, ‖w‖ ≤ (1/2 : ℝ) → F (T.map i (u,w)) = 2*w)
    (a : ∀ x ∈ L.component i, ∀ᶠ y in 𝓝 x,
      y ∈ (V i).carrier ↔ (F y).im = 0 ∧ (F y).re ≤ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
      (V i).carrier ∩ T.smallTube i r = T.initialRay i r ∧
      ∀ j, j ≠ i → Disjoint (V j).carrier (T.smallTube i r) := by
  let P (y : S (n+2)) :=
    (y ∈ (V i).carrier ↔ (F y).im = 0 ∧ (F y).re ≤ 0) ∧
      ∀ j, j ≠ i → y ∉ (V j).carrier
  have h (x : S (n+2)) (hx : x ∈ L.component i) : ∀ᶠ y in 𝓝 x, P y :=
    (a x hx).and (isolate d b hx)
  obtain ⟨r,u,v,k⟩ := T.uniform_radius i h
  refine ⟨r,u,v,T.initialRay_spec i (v.trans (by norm_num)) ?_,?_⟩
  · intro x w hw
    rw [(k x w hw).1,f x w (hw.trans v)]
  intro j ne
  rw [disjoint_left]
  rintro _ a ⟨⟨x,w⟩,hw,rfl⟩
  exact (k x w (mem_closedBall_zero_iff.mp hw.2)).2 j ne a

end Tubes
end Brunnian.AppendixTube
