import SurfaceConcordance.GraphSixAtlas
import SurfaceConcordance.GraphSixNonsep
import SurfaceConcordance.GraphSixGenus
import SurfaceConcordance.BlockAspherical

/-! The cyclic surfaces and torus live in one fixed quotient N. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

theorem inclusion_pi_injective (hd : 0 < d) (z : ↥(sheets d)) :
    Function.Injective (FundamentalGroup.map (inclusion d) z) :=
  inclusion_pi_of_base hd z (q_injective _)

theorem sheets_oriented (hd : 0 < d) : ClosedOriented 2 ↥(sheets d) := by
  letI : SecondCountableTopology N := double_oriented.1
  exact surface_closed.pullback (site d) (site_covering hd).isLocalHomeomorph

theorem sheets_genus (hd : 0 < d) (z : ↥(sheets d)) : HasSurfaceGenus z (d+1) :=
  genus_from_base surface_closed surface_genus hd z

theorem inclusion_range (d : ℕ) : range (inclusion d) = sheets d := Subtype.range_val

theorem sheets_lift_closed (d : ℕ) : IsClosedEmbedding (liftSheets d) :=
  (liftSheets d).continuous.isClosedEmbedding fun _ _ h => Subtype.ext (congrArg projection h)

theorem sheets_split (d : ℕ) :
    projection ⁻¹' sheets d = range (liftSheets d) ∪ range (invol.comp (liftSheets d)) ∧
    Disjoint (range (liftSheets d)) (range (invol.comp (liftSheets d))) := by
  constructor
  · ext z
    constructor
    · intro h
      let x : ↥(sheets d) := ⟨projection z,h⟩
      rcases (fibers (liftSheets d x) z).mp rfl with e|e
      · exact .inl ⟨x,e.symm⟩
      · exact .inr ⟨x,e.symm⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact x.property
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    have e : y = x := Subtype.ext (congrArg projection h)
    subst y
    exact invol_free _ h

/-- The domains are closed oriented smooth surfaces. The assertion about
their inclusion in N is topological. The same N and projection occur in
every genus, and the whole inverse image splits into two copies. -/
theorem surfaces_all_genera (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ ClosedOriented 2 S ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsClosedEmbedding f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        ∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l)) := by
  obtain _|d := g
  · omega
  by_cases hd : d = 0
  · subst d
    exact ⟨Tor,inferInstance,inferInstance,inferInstance,inferInstance,
      External.torus_surface.1,External.torus_surface.2,
      torusMap,torus_closed,torus_nonseparating,torus_pi_injective,
      torusLift,torus_lift_closed,torus_projection,torus_split⟩
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  refine ⟨↥(sheets d),inferInstance,inferInstance,inferInstance,
    isPathConnected_iff_pathConnectedSpace.mp (sheets_connected pos),sheets_oriented pos,
    sheets_genus pos,inclusion d,inclusion_closed d,?_,inclusion_pi_injective pos,
    liftSheets d,sheets_lift_closed d,sheets_projection d,?_⟩
  · rw [inclusion_range]
    exact sheets_nonseparating pos
  · rw [inclusion_range]
    exact sheets_split d
end SurfaceConcordance.GraphBuild.Cyclic

