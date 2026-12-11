import SurfaceConcordance.EightDiskInterior

/-! The orientation covering, an ordinary crosscap chart on a surface,
and the genus formula for finite coverings. None of the inputs mentions
the four-dimensional total space or its embeddings. -/
noncomputable section
namespace SurfaceConcordance
open Band Geometric Set Topology Manifold Filter DiskBundle
open scoped Manifold ContDiff
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

variable (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (Euc 2) B] [IsManifold (𝓡 2) ∞ B]

/-- For a closed connected smooth nonorientable surface the rank of
the free part of H₁ equals the crosscap number minus one. -/
def DiskBundle.NonorientableGenus (n : ℕ) : Prop :=
  ¬ Nonempty (OrientedAtlas 2 B) ∧
  ∀ b : B, Nonempty (Group.Abelianization (FundamentalGroup B b) ≃*
    Multiplicative ((Fin (n-1) → ℤ) × ZMod 2))

/-- Classical. Lee, Introduction to Smooth Manifolds, second edition,
Proposition 15.40 and Theorem 15.41, with the tautological orientation. -/
axiom External.orientation_surface_cover (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (Euc 2) B] [IsManifold (𝓡 2) ∞ B]
    (non : ¬ Nonempty (OrientedAtlas 2 B)) :
    ∃ E : Type, ∃ t : TopologicalSpace E, letI := t
    ∃ lp : LocallyPathConnectedSpace E, letI := lp
    ∃ haus : T2Space E, letI := haus
    ∃ comp : CompactSpace E, letI := comp
    ∃ pc : PathConnectedSpace E, letI := pc
    ∃ sc : SecondCountableTopology E, letI := sc
    ∃ ch : ChartedSpace (Euc 2) E, letI := ch
    ∃ sm : IsManifold (𝓡 2) ∞ E, letI := sm
    ∃ (o : OrientedAtlas 2 E) (π : C(E,B)) (D : Double π),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ D.Reverses o ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ D.deck

/-- Classical. Hirsch, Differential Topology, Chapter 9, Lemma 3.8
and the proof of Lemma 3.9. This is the cover over the open crosscap,
in the standard cylinder coordinates, with no condition on its placement.
Lee, Theorem 15.42, identifies the given double with the orientation cover. -/
axiom External.crosscap_cylinder (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (Euc 2) B] [IsManifold (𝓡 2) ∞ B]
    {E : Type} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [CompactSpace E] [ConnectedSpace E] [ChartedSpace (Euc 2) E] [IsManifold (𝓡 2) ∞ E]
    (non : ¬ Nonempty (OrientedAtlas 2 B))
    (o : OrientedAtlas 2 E) (π : C(E,B)) (D : Double π)
    (loc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) :
    ∃ j : C(Cylinder,E), Function.Injective j ∧
      (∀ z, j (twist z) = D.deck (j z)) ∧
      IsLocalDiffeomorph 𝓘(ℝ,Plane) (𝓡 2) ∞ (j ∘ angular)

/-- Classical. Multiplicativity of the Euler characteristic of a finite
cover, in surface coordinates. Hatcher, Algebraic Topology, Examples
2.36 and 2.37, Theorem 2.44, §2.2 Exercise 22, and Theorem 2A.1. -/
axiom External.surface_cover_euler (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (Euc 2) B] [IsManifold (𝓡 2) ∞ B]
    {E : Type} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [CompactSpace E] [ConnectedSpace E] [ChartedSpace (Euc 2) E] [IsManifold (𝓡 2) ∞ E]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (gen : NonorientableGenus B n) (o : OrientedAtlas 2 E) (π : C(E,B))
    (cov : IsCoveringMap π) (degree : ∀ b, Nat.card (π ⁻¹' {b}) = d) (x : E) :
    ∃ h : ℕ, HasSurfaceGenus x h ∧ 2 * h + 2 * d = 2 + d * n

namespace DiskBundle
theorem prepare_example (g : ℕ) (hg : 1 ≤ g) (gen : NonorientableGenus B (g+1)) :
    ∃ E : Type, ∃ t : TopologicalSpace E, letI := t
    ∃ lp : LocallyPathConnectedSpace E, letI := lp
    ∃ haus : T2Space E, letI := haus
    ∃ comp : CompactSpace E, letI := comp
    ∃ pc : PathConnectedSpace E, letI := pc
    ∃ sc : SecondCountableTopology E, letI := sc
    ∃ ch : ChartedSpace (Euc 2) E, letI := ch
    ∃ sm : IsManifold (𝓡 2) ∞ E, letI := sm
    ∃ (o : OrientedAtlas 2 E) (π : C(E,B)) (D : Double π),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ D.Reverses o ∧
      (∀ e, HasSurfaceGenus (S:=E) e g) ∧ D.Prepared := by
  obtain ⟨E,t,lp,haus,comp,pc,sc,ch,sm,o,π,D,loc,rev,deck⟩ :=
    External.orientation_surface_cover B gen.1
  letI := t
  letI := lp
  letI := haus
  letI := comp
  letI := pc
  letI := sc
  letI := ch
  letI := sm
  have rank (x : E) : HasSurfaceGenus x g := by
    obtain ⟨h,rk,eq⟩ := External.surface_cover_euler B (g+1) 2 (by omega) (by decide)
      gen o π D.covering D.two x
    exact (show h = g by omega) ▸ rk
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  letI := surface_group_infinite x g hg (rank x)
  letI : Infinite (FundamentalGroup B (π x)) :=
    Infinite.of_injective _ (projected_cover_injective π D.covering x)
  have asph := External.surface_contractible_cover B (π x)
  obtain ⟨j,inj,equiv,localj⟩ := External.crosscap_cylinder B gen.1 o π D loc
  have et : Patch.Etale (n:=2) (j ∘ angular) := by
    refine ⟨fun z => (localj z).contMDiffAt,fun z => ?_⟩
    have a := localj z
    exact ⟨a.localInverse,a.contMDiffAt_localInverse,a.localInverse_left_inv a.localInverse_mem_target,
      a.localInverse_eventuallyEq_right,a.localInverse_eventuallyEq_left⟩
  exact ⟨E,t,lp,haus,comp,pc,sc,ch,sm,o,π,D,loc,rev,rank,
    D.prepared_of_tube o rev deck asph j inj equiv et⟩

end DiskBundle
end SurfaceConcordance
