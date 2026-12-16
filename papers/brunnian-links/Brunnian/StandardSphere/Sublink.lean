module

public import Brunnian.StandardSphere.Exotic
public import Brunnian.Partner.DiskEdges

/-!
# Proper sublinks and relabellings

A sublink is selected by an injection of labels. Each proper selection
bounds disjoint smooth disks. A bijective selection retains the full
obstruction even when the component order is forgotten.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix
open scoped Manifold ContDiff

/-- Change the names of all components at once. -/
theorem ExoticBrunnian.relabel {ι κ : Type} {L U : ι → Region} (h : ExoticBrunnian L U)
    (e : κ ≃ ι) : ExoticBrunnian (L ∘ e) (U ∘ e) := by
  refine ⟨by rw [Nat.card_congr e]; exact h.components,
    ⟨fun i => h.link.sub (e i),fun i => h.link.spheres (e i),
      fun _ _ hij => h.link.disjoint (e.injective.ne hij)⟩,?_,h.topological.reindex e,?_,?_⟩
  · obtain ⟨a,ha,da,ba⟩ := h.unlink
    exact ⟨a ∘ e,fun i => ha (e i),fun _ _ hij => da (e.injective.ne hij),fun i => ba (e i)⟩
  · intro D hD
    have ne : e '' D ≠ univ := by
      intro he
      exact hD (e.injective.image_injective (he.trans (image_univ.trans e.surjective.range_eq).symm))
    exact (h.proper (e '' D) ne).reindex (fun i : D => ⟨e i,mem_image_of_mem _ i.property⟩)
  · rintro ⟨f,hf,he⟩
    exact h.exotic ⟨f,hf,(congrArg (f '' ·) (e.surjective.iUnion_comp L).symm).trans
      (he.trans (e.surjective.iUnion_comp U))⟩

namespace Appendix.Link

variable {n k m : ℕ}

/-- Keep the components named by an injective selection in its specified order. -/
def select (L : Link n m) (e : Fin k ↪ Fin m) : Link n k where
  param := L.param ∘ e
  embedded i := L.embedded (e i)
  disjoint _ _ h := L.disjoint (e.injective.ne h)

theorem select_support (L : Link n m) (e : Fin k ↪ Fin m) (he : Surjective e) :
    (L.select e).support = L.support :=
  he.iUnion_comp L.component

theorem IsUnlink.select {L : Link n m} (h : L.IsUnlink) (e : Fin k ↪ Fin m) :
    (L.select e).IsUnlink := by
  obtain ⟨a,ha,da,ba⟩ := h
  exact ⟨a ∘ e,fun i => ha (e i),fun _ _ hij => da (e.injective.ne hij),fun i => ba (e i)⟩

variable {L U : Link 2 m}

namespace ExoticBrunnian

variable (h : L.ExoticBrunnian U)
include h

theorem no_relabel (σ : Equiv.Perm (Fin m)) :
    ¬ ∃ J : SmoothMotion 4, ∀ i, J.atTime 1 '' L.component i = U.component (σ i) := by
  rintro ⟨J,hJ⟩
  refine h.exotic ⟨J.atTime 1,?_⟩
  unfold support
  rw [image_iUnion]
  exact (iUnion_congr hJ).trans (σ.surjective.iUnion_comp U.component)

theorem proper_iff (D : Set (Fin m)) :
    (∃ J : SmoothMotion 4, ∀ i ∈ D, J.atTime 1 '' L.component i = U.component i) ↔
      D ≠ univ := by
  refine ⟨?_,h.proper D⟩
  rintro ⟨J,hJ⟩ rfl
  exact h.no_relabel (Equiv.refl _) ⟨J,fun i => hJ i trivial⟩

theorem select_ordered (e : Fin k ↪ Fin m) (he : ¬ Surjective e) :
    ∃ J : SmoothMotion 4, ∀ i, J.atTime 1 '' (L.select e).component i =
      (U.select e).component i := by
  obtain ⟨J,hJ⟩ := h.proper (range e) (fun eq => he (range_eq_univ.mp eq))
  exact ⟨J,fun i => hJ (e i) (mem_range_self i)⟩

theorem select_smooth_iff (e : Fin k ↪ Fin m) :
    (L.select e).SmoothlyIsotopic (U.select e) ↔ ¬ Surjective e := by
  constructor
  · rintro ⟨J,hJ⟩ he
    rw [L.select_support e he,U.select_support e he] at hJ
    exact h.not_smoothlyIsotopic ⟨J,hJ⟩
  · intro he
    obtain ⟨J,hJ⟩ := h.select_ordered e he
    refine ⟨J,?_⟩
    unfold support
    rw [image_iUnion]
    exact iUnion_congr hJ

/-- The selected proper sublink itself bounds disjoint smooth disks. -/
theorem select_unlink (e : Fin k ↪ Fin m) (he : ¬ Surjective e) : (L.select e).IsUnlink := by
  have iso := ((L.select e).ordered_smooth_iff (U.select e) (by decide)).mp
    (h.select_ordered e he)
  exact (L.select e).isUnlink_iff.mpr
    (((U.select e).isUnlink_iff.mp (h.unlink.select e)).via_isotopy
      (iso.symm (empty_subset _) (L.select e).system.sub))

theorem not_unlink (move : DiskIsotopy) : ¬ L.IsUnlink := by
  intro hl
  have iso := (L.isUnlink_iff.mp hl).isotopic (U.isUnlink_iff.mp h.unlink) move (edge_disk 2)
  exact ((L.exotic_iff U).mp h).exotic (iso.pair (empty_subset _))

theorem select_unlink_iff (move : DiskIsotopy) (e : Fin k ↪ Fin m) :
    (L.select e).IsUnlink ↔ ¬ Surjective e := by
  refine ⟨fun hl => ?_,h.select_unlink e⟩
  have iso := ((L.select e).isUnlink_iff.mp hl).isotopic
    ((U.select e).isUnlink_iff.mp (h.unlink.select e)) move (edge_disk 2)
  obtain ⟨J,hJ⟩ := ((L.select e).ordered_smooth_iff (U.select e) (by decide)).mpr iso
  apply (h.select_smooth_iff e).mp
  refine ⟨J,?_⟩
  unfold support
  rw [image_iUnion]
  exact iUnion_congr hJ

end ExoticBrunnian
end Appendix.Link
end Brunnian
