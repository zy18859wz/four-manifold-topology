module

public import Brunnian.StandardSphere.Unlink
public import Brunnian.TheoremB

/-!
# Exotic Brunnian links on Mathlib's round sphere

The positive isotopies carry each specified component. The obstruction
excludes any ambient diffeomorphism that carries the supports to one
another. An infinite family has a single common unlink for comparison.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Manifold
open scoped ContDiff Manifold

variable {m : ℕ}

namespace Appendix.Link

/-- The exotic Brunnian property with the prescribed matching to a smooth unlink. -/
structure ExoticBrunnian (L U : Link 2 m) : Prop where
  components : 2 ≤ m
  unlink : U.IsUnlink
  topological : ∃ J : TopologicalMotion 4, ∀ i, J.atTime 1 '' L.component i = U.component i
  proper : ∀ D : Set (Fin m), D ≠ univ →
    ∃ J : SmoothMotion 4, ∀ i ∈ D, J.atTime 1 '' L.component i = U.component i
  exotic : ¬ ∃ e : S 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ S 4, e '' L.support = U.support

/-- Infinitely many pairwise inequivalent links compared to the same unlink. -/
structure ExoticFamily (L : ℕ → Link 2 m) (U : Link 2 m) : Prop where
  exotic : ∀ n, (L n).ExoticBrunnian U
  distinct : Pairwise fun i j =>
    ¬ ∃ e : S 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ S 4, e '' (L i).support = (L j).support

theorem exotic_iff (L U : Link 2 m) :
    L.ExoticBrunnian U ↔ Brunnian.ExoticBrunnian L.coordinates U.coordinates := by
  have dim : 2 + 2 < 10 := by decide
  constructor
  · intro h
    exact ⟨by simpa using h.components,L.system,U.isUnlink_iff.mp h.unlink,
      (L.ordered_top_iff U dim).mp h.topological,
      fun D hD => (L.sublink_smooth_iff U dim D).mp (h.proper D hD),
      fun p => h.exotic ((L.pair_iff U dim).mpr p)⟩
  · intro h
    exact ⟨by simpa using h.components,U.isUnlink_iff.mpr h.unlink,
      (L.ordered_top_iff U dim).mpr h.topological,
      fun D hD => (L.sublink_smooth_iff U dim D).mpr (h.proper D hD),
      fun p => h.exotic ((L.pair_iff U dim).mp p)⟩

variable {L U : Link 2 m}

theorem ExoticBrunnian.topologicallyIsotopic (h : L.ExoticBrunnian U) :
    L.TopologicallyIsotopic U := by
  obtain ⟨J,hJ⟩ := h.topological
  refine ⟨J,?_⟩
  unfold support
  rw [image_iUnion]
  exact iUnion_congr hJ

theorem ExoticBrunnian.not_smoothlyIsotopic (h : L.ExoticBrunnian U) :
    ¬ L.SmoothlyIsotopic U := by
  rintro ⟨J,hJ⟩
  exact h.exotic ⟨J.atTime 1,hJ⟩

theorem ExoticFamily.not_smoothlyIsotopic {A : ℕ → Link 2 m} (h : ExoticFamily A U)
    {i j : ℕ} (hne : i ≠ j) : ¬ (A i).SmoothlyIsotopic (A j) := by
  rintro ⟨J,hJ⟩
  exact h.distinct hne ⟨J.atTime 1,hJ⟩

theorem ExoticFamily.injective {A : ℕ → Link 2 m} (h : ExoticFamily A U) : Injective A := by
  intro i j he
  by_contra hne
  apply h.distinct hne
  rw [he]
  exact ⟨Diffeomorph.refl _ _ ∞,image_id _⟩

end Appendix.Link

open Appendix StandardSphere

theorem ExoticBrunnian.mathlib {D U : Fin m → Region} (h : ExoticBrunnian D U) :
    ∃ L K : Link 2 m, L.coordinates = D ∧ K.coordinates = U ∧ L.ExoticBrunnian K := by
  obtain ⟨L,rfl⟩ := (link_iff D).mp h.link
  obtain ⟨K,rfl⟩ := (link_iff U).mp h.unlink.system
  exact ⟨L,K,rfl,rfl,(L.exotic_iff K).mpr h⟩

theorem TheoremAConclusion.mathlib {D U : LinkData (Fin m)} (h : TheoremAConclusion D U) :
    ∃ L K : Link 2 m, L.coordinates = D.L ∧ K.coordinates = U.L ∧ L.ExoticBrunnian K :=
  h.exotic.mathlib

theorem SphereFamily.mathlib {D : ℕ → LinkData (Fin m)} {U : LinkData (Fin m)}
    (h : SphereFamily D (fun _ => U)) :
    ∃ (L : ℕ → Link 2 m) (K : Link 2 m), (∀ i, (L i).coordinates = (D i).L) ∧
      K.coordinates = U.L ∧ Link.ExoticFamily L K := by
  obtain ⟨K,hK⟩ := (link_iff U.L).mp (h.exotic 0).exotic.unlink.system
  choose L hL using fun i => (link_iff (D i).L).mp (h.exotic i).exotic.link
  refine ⟨L,K,hL,hK,fun i => ?_,?_⟩
  · rw [(L i).exotic_iff K,hL,hK]
    exact (h.exotic i).exotic
  · intro i j hij p
    have hp := ((L i).pair_iff (L j) (by decide)).mp p
    rw [hL,hL] at hp
    exact (h.distinct hij).pair hp

end Brunnian
