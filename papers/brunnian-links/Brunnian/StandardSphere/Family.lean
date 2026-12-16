module

public import Brunnian.StandardSphere.Sublink

/-!
# Comparing members of an exotic family

All members are topologically isotopic with their specified labels. Each
proper selection is smoothly isotopic across the family. The disk motion
theorem allows an arbitrary matching of two proper selections.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.Link
open Set Function
open scoped Manifold ContDiff

variable {m k : ℕ} {L U : Link 2 m} {A : ℕ → Link 2 m}

theorem selection_proper_iff (e : Fin k ↪ Fin m) : ¬ Surjective e ↔ k < m := by
  constructor
  · intro h
    simpa using Fintype.card_lt_of_injective_not_surjective e e.injective h
  · intro h hs
    have q : m ≤ k := by simpa using Fintype.card_le_of_surjective e hs
    exact h.not_ge q

theorem ExoticBrunnian.proper_unlink (h : L.ExoticBrunnian U) (e : Fin k ↪ Fin m)
    (hk : k < m) : (L.select e).IsUnlink :=
  h.select_unlink e ((selection_proper_iff e).mpr hk)

theorem IsUnlink.match (move : DiskIsotopy) (hl : L.IsUnlink) (hu : U.IsUnlink) :
    ∃ J : SmoothMotion 4, ∀ i, J.atTime 1 '' L.component i = U.component i :=
  (L.ordered_smooth_iff U (by decide)).mpr
    ((L.isUnlink_iff.mp hl).isotopic (U.isUnlink_iff.mp hu) move (edge_disk 2))

theorem ExoticBrunnian.match_proper (h : L.ExoticBrunnian U) (move : DiskIsotopy)
    (e : Fin k ↪ Fin m) (hk : k < m) {K : Link 2 k} (hK : K.IsUnlink) :
    ∃ J : SmoothMotion 4, ∀ i, J.atTime 1 '' L.component (e i) = K.component i :=
  (h.proper_unlink e hk).match move hK

namespace ExoticFamily

variable (h : ExoticFamily A U)
include h

theorem topological (i j : ℕ) :
    ∃ J : TopologicalMotion 4, ∀ a, J.atTime 1 '' (A i).component a = (A j).component a := by
  have hi := ((A i).exotic_iff U).mp (h.exotic i)
  have hj := ((A j).exotic_iff U).mp (h.exotic j)
  exact ((A i).ordered_top_iff (A j) (by decide)).mpr
    (hi.topological.trans (hj.topological.symm (empty_subset _) hj.link.sub) hi.link.sub)

theorem topologicallyIsotopic (i j : ℕ) : (A i).TopologicallyIsotopic (A j) := by
  obtain ⟨J,hJ⟩ := h.topological i j
  refine ⟨J,?_⟩
  unfold support
  rw [image_iUnion]
  exact iUnion_congr hJ

theorem proper (i j : ℕ) (D : Set (Fin m)) (hne : D ≠ univ) :
    ∃ J : SmoothMotion 4, ∀ a ∈ D, J.atTime 1 '' (A i).component a = (A j).component a := by
  have hi := ((A i).exotic_iff U).mp (h.exotic i)
  have hj := ((A j).exotic_iff U).mp (h.exotic j)
  exact ((A i).sublink_smooth_iff (A j) (by decide) D).mpr
    ((hi.proper D hne).trans ((hj.proper D hne).symm (empty_subset _)
      (fun a => hj.link.sub a)) (fun a => hi.link.sub a))

theorem proper_iff {i j : ℕ} (hij : i ≠ j) (D : Set (Fin m)) :
    (∃ J : SmoothMotion 4, ∀ a ∈ D, J.atTime 1 '' (A i).component a = (A j).component a) ↔
      D ≠ univ := by
  refine ⟨?_,h.proper i j D⟩
  rintro ⟨J,hJ⟩ rfl
  refine h.not_smoothlyIsotopic hij ⟨J,?_⟩
  unfold support
  rw [image_iUnion]
  exact iUnion_congr (fun a => hJ a trivial)

/-- The matching can be prescribed even if the selected label sets differ. -/
theorem match_proper (move : DiskIsotopy) (i j : ℕ) (e f : Fin k ↪ Fin m) (hk : k < m) :
    ∃ J : SmoothMotion 4, ∀ a,
      J.atTime 1 '' (A i).component (e a) = (A j).component (f a) :=
  (h.exotic i).match_proper move e hk ((h.exotic j).proper_unlink f hk)

end ExoticFamily
end Brunnian.Appendix.Link
