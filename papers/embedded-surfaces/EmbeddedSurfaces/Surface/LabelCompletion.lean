import EmbeddedSurfaces.Surface.LabelClasses
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card

/-! Finite stabilizer descent for ordered systems of actual simple curves, §12. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Labels
variable (S : ClosedOriented 2)

/-- Fix each labelled unoriented curve in the list. -/
def stabilizer (D : List (CurveClass S)) : Subgroup (MappingClass S) where
  carrier := {f | ∀ d ∈ D, f • d = d}
  one_mem' _ _ := one_smul _ _
  mul_mem' {g h} hg hh d hd := by rw [mul_smul, hh d hd, hg d hd]
  inv_mem' {g} hg d hd := inv_smul_eq_iff.mpr (hg d hd).symm

/-- A nontrivial surface mapping class fixing a nonseparating curve moves a
nonseparating curve meeting it once. This geometric detection lemma of §12 is
an explicit hypothesis of the extension theorem below. -/
def DualDetection : Prop :=
  ∀ c, Nonseparating S c → ∀ f : MappingClass S, f ≠ 1 → f • c = c →
    ∃ d, Nonseparating S d ∧ MeetOnce S c d ∧ f • d ≠ d

/-- Complete a given start with finite stabilizer by appending distinct
duals of its last curve. The starting filling subsystem is retained in order. -/
theorem complete (detect : DualDetection S) (start : List (CurveClass S)) (c : CurveClass S)
    (distinct : (start ++ [c]).Nodup) (successive : (start ++ [c]).IsChain (MeetOnce S))
    (nonsep : ∀ d ∈ start ++ [c], Nonseparating S d)
    (finite : (stabilizer S (start ++ [c]) : Set (MappingClass S)).Finite) :
    ∃ tail, let D := start ++ [c] ++ tail
            D.Nodup ∧ D.IsChain (MeetOnce S) ∧ (∀ d ∈ D, Nonseparating S d) ∧
              stabilizer S D = ⊥ := by
  classical
  let L := start ++ [c]
  by_cases done : stabilizer S L = ⊥
  · refine ⟨[], ?_⟩
    simp only [List.append_nil]
    exact ⟨distinct,successive,nonsep,done⟩
  have witness : ∃ f ∈ stabilizer S L, f ≠ 1 := by
    by_contra! h
    exact done (le_bot_iff.mp fun f hf => Subgroup.mem_bot.mpr (h f hf))
  obtain ⟨f,hf,hne⟩ := witness
  have hlast : c ∈ L := by simp [L]
  obtain ⟨d,hns,hd,hm⟩ := detect c (nonsep _ hlast) f hne (hf c hlast)
  have fresh : d ∉ L := fun h => hm (hf d h)
  have sub : (stabilizer S (L ++ [d]) : Set _) ⊆ (stabilizer S L : Set (MappingClass S)) :=
    fun _ h a ha => h a (List.mem_append_left _ ha)
  have strict : (stabilizer S (L ++ [d]) : Set _) ⊂ (stabilizer S L : Set (MappingClass S)) :=
    by
    refine Set.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
    intro he
    have hnew : f ∈ (stabilizer S (L ++ [d]) : Set (MappingClass S)) := by rw [he]; exact hf
    exact hm (hnew d (by simp))
  have dec := Set.ncard_lt_ncard strict finite
  obtain ⟨tail,ht⟩ := complete detect L d (List.nodup_append'.mpr ⟨distinct, by simp, by simpa using fresh⟩)
    (successive.append (by simp) (by simpa [L] using hd))
    (by intro a ha; rcases List.mem_append.mp ha with ha | ha
        · exact nonsep a ha
        · exact (List.mem_singleton.mp ha).symm ▸ hns)
    (finite.subset sub)
  exact ⟨d :: tail, by simpa [List.append_assoc,L] using ht⟩
termination_by (stabilizer S (start ++ [c]) : Set (MappingClass S)).ncard
decreasing_by exact dec

/-- A compatible ambient homeomorphism acts on each labelled curve through
its genuine surface mapping class. Curve recovery on the completed list
implies both topological and smooth rigidity. -/
theorem extendable_eq_bot {X : ClosedOriented 4} (F : SurfaceIn X) (D : List (CurveClass F.surface))
    (trivial : stabilizer F.surface D = ⊥)
    (fixed : ∀ p ∈ compatible F, ∀ d ∈ D, surfaceClass F p • d = d) :
    topExtendable F = ⊥ ∧ smoothExtendable F = ⊥ := by
  have h : topExtendable F = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨p,hp,rfl⟩
    rw [← trivial]; exact fixed p hp
  exact ⟨h,smoothExtendable_eq_bot F h⟩

end EmbeddedSurfaces.Geometry.Labels
