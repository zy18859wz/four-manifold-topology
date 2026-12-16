module

public import Brunnian.StandardDisk.Caps
public import Brunnian.StandardDisk.Matched
public import Brunnian.StandardDisk.Prescribed
public import Brunnian.Euclidean.Conclusions

/-!
# Exotic Brunnian disk families

The smooth obstruction concerns the ambient ball and the unlabelled
support. The positive isotopies carry the specified labels. The chosen
compact exteriors are homeomorphic. The smooth obstructions on the
open complements apply to every choice of compact exteriors.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk.Link
open Set Function
open Appendix (E)
open scoped Manifold ContDiff

variable {m : ℕ}

/-- Neither obstruction imposes conditions on the boundary action or labels. -/
structure Distinct (L K : Link m) : Prop where
  pair : ¬ ∃ e : B 4 ≃ₜ B 4, Diffeomorphism e ∧ e '' L.support = K.support
  complement : ¬ Nonempty (L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ K.domain)

/-- The relative conclusions for a single disk link. -/
structure ExoticBrunnian (L U : Link m) : Prop where
  components : 2 ≤ m
  parallel : U.Parallel
  near : L.InCollar U
  proper : ∀ A : Set (Fin m), A ≠ univ →
    ∃ J : SmoothMotion 4, J.Fixes (face 4) ∧ ∀ i ∈ A, J.atTime 1 '' L.component i = U.component i
  exotic : L.Distinct U

/-- The standard exterior and the two charts of the double are fixed
for the entire family. Each capped link has the full sphere conclusions. -/
structure ExoticFamily (L : ℕ → Link m) (U : Link m) : Prop where
  member : ∀ n, (L n).ExoticBrunnian U
  distinct : Pairwise fun i j => (L i).Distinct (L j)
  exteriors : ∃ (A : Set (E 4)) (F : ℕ → Set (E 4)), U.Exterior A ∧
    ∀ n, (L n).Exterior (F n) ∧ Nonempty (F n ≃ₜ A)
  capping : ∃ (c : DoubleChart) (S : ℕ → Appendix.Link 2 m) (K : Appendix.Link 2 m),
    c.capWith U U = K.component ∧ (∀ n, c.capWith U (L n) = (S n).component) ∧
    Appendix.Link.SatelliteFamily S K

variable {L K U : Link m} {A F : Set (E 4)} {V : ℕ → Link m}

theorem Distinct.exteriors (h : L.Distinct K) (a : L.Exterior A) (f : K.Exterior F) :
    (¬ SmoothEquivalent A F) ∧ ¬ Nonempty (interiorDomain A ≃ₘ⟮𝓡 4,𝓡 4⟯ interiorDomain F) :=
  exterior_obstruction h.complement a f

theorem Distinct.no_motion (h : L.Distinct K) :
    ¬ ∃ J : SmoothMotion 4, J.atTime 1 '' L.support = K.support := by
  rintro ⟨J,e⟩
  exact h.pair ⟨J.atTime 1,J.diffeomorphism 1,e⟩

theorem Distinct.proper (h : L.Distinct K) {D : Set (Fin m)}
    (p : ∃ J : SmoothMotion 4, J.Fixes (face 4) ∧
      ∀ i ∈ D, J.atTime 1 '' L.component i = K.component i) : D ≠ univ := by
  rintro rfl
  obtain ⟨J,_,e⟩ := p
  refine h.no_motion ⟨J,?_⟩
  rw [support,support,image_iUnion]
  exact iUnion_congr fun i => e i trivial

theorem ExoticBrunnian.boundary (h : L.ExoticBrunnian U) (i : Fin m) :
    L.boundary i = U.boundary i := h.near.boundary i

theorem ExoticBrunnian.topological (h : L.ExoticBrunnian U) :
    ∃ J : TopologicalMotion 4, J.Fixes (face 4) ∧
      ∀ i, J.atTime 1 '' L.component i = U.component i :=
  h.near.relative

theorem ExoticBrunnian.proper_iff (h : L.ExoticBrunnian U) (D : Set (Fin m)) :
    (∃ J : SmoothMotion 4, J.Fixes (face 4) ∧
      ∀ i ∈ D, J.atTime 1 '' L.component i = U.component i) ↔ D ≠ univ :=
  ⟨h.exotic.proper,h.proper D⟩

theorem ExoticBrunnian.open_types (h : L.ExoticBrunnian U) :
    Nonempty (L.domain ≃ₜ U.domain) ∧ ¬ Nonempty (L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ U.domain) :=
  ⟨⟨(complement_homeo h.near.relative).choose⟩,h.exotic.complement⟩

namespace ExoticFamily

variable (h : ExoticFamily V U)
include h

theorem injective : Injective V := by
  intro i j e
  by_contra ne
  apply (h.distinct ne).complement
  rw [e]
  exact ⟨Diffeomorph.refl _ _ ∞⟩

theorem open_types {i j : ℕ} (ne : i ≠ j) :
    Nonempty ((V i).domain ≃ₜ (V j).domain) ∧ ¬ Nonempty ((V i).domain ≃ₘ⟮𝓡 4,𝓡 4⟯ (V j).domain) := by
  obtain ⟨a⟩ := (h.member i).open_types.1
  obtain ⟨b⟩ := (h.member j).open_types.1
  exact ⟨⟨a.trans b.symm⟩,(h.distinct ne).complement⟩

/-- All choices of tubes and compact smoothings on both sides. -/
theorem any_exteriors {i j : ℕ} (ne : i ≠ j) (a : (V i).Exterior A) (f : (V j).Exterior F) :
    (¬ SmoothEquivalent A F) ∧ ¬ Nonempty (interiorDomain A ≃ₘ⟮𝓡 4,𝓡 4⟯ interiorDomain F) :=
  (h.distinct ne).exteriors a f

theorem compact_types :
    ∃ F : ℕ → Set (E 4), (∀ n, (V n).Exterior (F n)) ∧
      Pairwise fun i j => Nonempty (F i ≃ₜ F j) ∧ (¬ SmoothEquivalent (F i) (F j)) ∧
        ¬ Nonempty (interiorDomain (F i) ≃ₘ⟮𝓡 4,𝓡 4⟯ interiorDomain (F j)) := by
  obtain ⟨_,F,_,e⟩ := h.exteriors
  refine ⟨F,fun n => (e n).1,fun i j ne => ?_⟩
  obtain ⟨a⟩ := (e i).2
  obtain ⟨b⟩ := (e j).2
  exact ⟨⟨a.trans b.symm⟩,h.any_exteriors ne (e i).1 (e j).1⟩

theorem topological (i j : ℕ) : Isotopic false (face 4) (V i).component (V j).component := by
  have a := ((V i).isotopic_iff false U).mp (h.member i).topological
  have b := ((V j).isotopic_iff false U).mp (h.member j).topological
  exact ((V i).isotopic_iff false (V j)).mpr
    (a.trans (b.symm (sphere_disk_subset 3) (V j).coordinates_subset) (V i).coordinates_subset)

theorem proper (i j : ℕ) (D : Set (Fin m)) (hd : D ≠ univ) :
    ∃ J : SmoothMotion 4, J.Fixes (face 4) ∧
      ∀ a ∈ D, J.atTime 1 '' (V i).component a = (V j).component a := by
  have a := ((V i).sublink_iff true U D).mp ((h.member i).proper D hd)
  have b := ((V j).sublink_iff true U D).mp ((h.member j).proper D hd)
  exact ((V i).sublink_iff true (V j) D).mpr
    (a.trans (b.symm (sphere_disk_subset 3) (fun _ => (V j).coordinates_subset _))
      (fun _ => (V i).coordinates_subset _))

theorem proper_iff {i j : ℕ} (ne : i ≠ j) (D : Set (Fin m)) :
    (∃ J : SmoothMotion 4, J.Fixes (face 4) ∧
      ∀ a ∈ D, J.atTime 1 '' (V i).component a = (V j).component a) ↔ D ≠ univ :=
  ⟨(h.distinct ne).proper,h.proper i j D⟩

end ExoticFamily
end Brunnian.StandardDisk.Link
