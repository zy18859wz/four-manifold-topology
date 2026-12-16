module

public import Brunnian.Atlas.Compact
public import Brunnian.Atlas.Essential
public import Brunnian.Paper.SectionTwo

/-!
# Theorem 2.1 for any compact connected smooth atlas

The source need not be specified by a Euclidean realization. Compactness
and connectedness suffice to obtain second countability and path
connectedness in the given topology. Each occurrence of the action on
the fundamental group uses the actual continuous map of spaces.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Paper
open Set Function Library Classifying SphereTopology

variable {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E] [ConnectedSpace E]

theorem theorem_2_1_atlas (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)
    (A : Atlas 4 E) (h : A.StandardBoundary) :
    (A.EssentialEmbedding ↔ A.HandleEmbedding) ∧
    (A.HandleEmbedding ↔ A.StandardInterior) := by
  obtain ⟨P⟩ := A.compact_realization l.whitney le_rfl
  rw [P.essential_iff,P.handle_iff,P.standard_iff]
  exact theorem_2_1 g s d l P.compact (P.boundary_iff.mp h)

/-- The comment following Theorem 2.1 holds for each embedding and
every basepoint. No finite-cover argument is required. -/
theorem essential_injective (W : Whitney) (v : CollaredVanKampen)
    (A : Atlas 4 E) (h : A.StandardBoundary)
    {m : ℕ} {J : Four} (hJ : IsJ m J) (f : C(E,J.pts))
    (hf : A.Embedding (Atlas.native J) f univ univ)
    {x : E} (k : ∃ g, FundamentalGroup.map f x g ≠ 1) (y : E) :
    Injective (FundamentalGroup.map f y) := by
  obtain ⟨P⟩ := A.compact_realization W le_rfl
  obtain ⟨i,_,z⟩ := P.realize (Realization.native J) f hf
  have hi : i.Essential := (z x).properties.2.2.mp k
  obtain ⟨D,j,_,hd,_,bj⟩ := P.boundary_iff.mp h
  obtain ⟨e⟩ := seam_group sphere_two D hd
  let a := e.trans (j.equiv bj)
  obtain ⟨b⟩ := standard_free (standard_sum_groups sphere_three (standard_excision v))
    sphere_three sphere_four hJ
  exact (z y).properties.1.mpr (cyclic_injective_free i.π a b (hi.generator a))

end Brunnian.Paper
