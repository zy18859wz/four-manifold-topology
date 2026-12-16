module

public import Brunnian.StandardSphere.SmoothTrack

/-!
# Comparing isotopy on round spheres

Labelled motions preserve any prescribed relative set. The unlabelled
versions use the support of a link and agree with the two isotopy
relations in the appendix.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Appendix Set Function

namespace StandardSphere

variable {n : ℕ} {ι : Type}

/-- Labelled topological ambient isotopy relative to R. -/
def TopIsotopic (R : Set (S n)) (L K : ι → Set (S n)) : Prop :=
  ∃ J : TopologicalMotion n, (∀ t, ∀ x ∈ R, J.atTime t x = x) ∧
    ∀ i, J.atTime 1 '' L i = K i

/-- Labelled smooth ambient isotopy relative to R, with smooth real time. -/
def SmoothIsotopic (R : Set (S n)) (L K : ι → Set (S n)) : Prop :=
  ∃ J : SmoothMotion n, (∀ t, ∀ x ∈ R, J.atTime t x = x) ∧
    ∀ i, J.atTime 1 '' L i = K i

theorem top_isotopic_iff (hn : n < 10) (R : Set (S n)) (L K : ι → Set (S n)) :
    TopIsotopic R L K ↔ Isotopic false (sphere n) (point '' R) (marks L) (marks K) := by
  constructor
  · rintro ⟨J,fix,h⟩
    obtain ⟨H,hf,_⟩ := realize_tracks (s := false) hn J fix (by simp) (by simp)
    have eq (x : S n) : H.last (point x) = point (J.atTime 1 x) :=
      congrArg Prod.snd (hf 1 x)
    exact ⟨H,fun i => (mark_iff hn eq _ _).mp (h i)⟩
  · rintro ⟨H,h⟩
    obtain ⟨J,hf,_,fix⟩ := recover_top hn H
    have eq (x : S n) : H.last (point x) = point (J.atTime 1 x) :=
      congrArg Prod.snd (hf 1 x)
    exact ⟨J,fix,fun i => (mark_iff hn eq _ _).mpr (h i)⟩

theorem smooth_isotopic_iff (hn : n < 10) (R : Set (S n)) (L K : ι → Set (S n)) :
    SmoothIsotopic R L K ↔ Isotopic true (sphere n) (point '' R) (marks L) (marks K) := by
  constructor
  · rintro ⟨J,fix,h⟩
    obtain ⟨H,hf,_⟩ := realize_smooth hn J fix
    have eq (x : S n) : H.last (point x) = point (J.atTime 1 x) :=
      congrArg Prod.snd (hf 1 x)
    exact ⟨H,fun i => (mark_iff hn eq _ _).mp (h i)⟩
  · rintro ⟨H,h⟩
    obtain ⟨J,hf,_,fix⟩ := recover_smooth hn H
    have eq (x : S n) : H.last (point x) = point (J.atTime 1 x) := by
      have k := hf 1 x
      rw [clock_one] at k
      exact congrArg Prod.snd k
    exact ⟨J,fix,fun i => (mark_iff hn eq _ _).mpr (h i)⟩

theorem top_empty_iff (hn : n < 10) (L K : ι → Set (S n)) :
    (∃ J : TopologicalMotion n, ∀ i, J.atTime 1 '' L i = K i) ↔
      Isotopic false (sphere n) ∅ (marks L) (marks K) := by
  simpa [TopIsotopic] using top_isotopic_iff hn ∅ L K

theorem smooth_empty_iff (hn : n < 10) (L K : ι → Set (S n)) :
    (∃ J : SmoothMotion n, ∀ i, J.atTime 1 '' L i = K i) ↔
      Isotopic true (sphere n) ∅ (marks L) (marks K) := by
  simpa [SmoothIsotopic] using smooth_isotopic_iff hn ∅ L K

end StandardSphere

namespace Appendix.Link
open StandardSphere

variable {n m : ℕ} (L K : Link n m)

theorem topologicallyIsotopic_iff (hn : n + 2 < 10) :
    L.TopologicallyIsotopic K ↔
      ∃ H : Motion false (sphere (n+2)) ∅,
        H.last '' (⋃ i, L.coordinates i) = ⋃ i, K.coordinates i := by
  rw [L.coordinates_support,K.coordinates_support]
  simpa [TopologicallyIsotopic,Isotopic,marks] using
    top_empty_iff hn (fun _ : Unit => L.support) (fun _ => K.support)

theorem smoothlyIsotopic_iff (hn : n + 2 < 10) :
    L.SmoothlyIsotopic K ↔
      ∃ H : Motion true (sphere (n+2)) ∅,
        H.last '' (⋃ i, L.coordinates i) = ⋃ i, K.coordinates i := by
  rw [L.coordinates_support,K.coordinates_support]
  simpa [SmoothlyIsotopic,Isotopic,marks] using
    smooth_empty_iff hn (fun _ : Unit => L.support) (fun _ => K.support)

theorem ordered_top_iff (hn : n + 2 < 10) :
    (∃ J : TopologicalMotion (n+2), ∀ i, J.atTime 1 '' L.component i = K.component i) ↔
      Isotopic false (sphere (n+2)) ∅ L.coordinates K.coordinates :=
  top_empty_iff hn L.component K.component

theorem ordered_smooth_iff (hn : n + 2 < 10) :
    (∃ J : SmoothMotion (n+2), ∀ i, J.atTime 1 '' L.component i = K.component i) ↔
      Isotopic true (sphere (n+2)) ∅ L.coordinates K.coordinates :=
  smooth_empty_iff hn L.component K.component

theorem sublink_smooth_iff (hn : n + 2 < 10) (D : Set (Fin m)) :
    (∃ J : SmoothMotion (n+2), ∀ i ∈ D, J.atTime 1 '' L.component i = K.component i) ↔
      Isotopic true (sphere (n+2)) ∅ (fun i : D => L.coordinates i)
        (fun i : D => K.coordinates i) := by
  have e := smooth_empty_iff hn (fun i : D => L.component i) (fun i : D => K.component i)
  simp only [Subtype.forall] at e
  exact e

end Appendix.Link
end Brunnian
