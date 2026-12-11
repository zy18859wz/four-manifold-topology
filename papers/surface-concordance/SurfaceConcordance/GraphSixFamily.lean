import SurfaceConcordance.GraphSixBicollars
import SurfaceConcordance.GraphSixLabels
import SurfaceConcordance.GraphSixBand

/-! The surface, essential circle, attached bands and based core labels
in one fixed three-manifold and one fixed covering, for all genera. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius rim)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem boundaryN_infinite (k : ℤ) (h : boundaryN ^ k = 1) : k = 0 := by
  apply Klein.boundary_infinite k
  apply bundle_pi_injective
  rw [map_zpow,map_one]
  exact h

variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}

theorem circle_essential (H : oldCircle.Homotopy (f.comp c)) (k : ℤ)
    (h : (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1) :
    k = 0 := by
  have e : surfaceHom f (c 0) (accessPath H)
      (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) = boundaryN :=
    (cylinder_relation (f:=f) (c:=c) (F:=oldCircle) basepoint H).trans old_boundary
  apply boundaryN_infinite
  rw [← e,← map_zpow,h,map_one]

theorem circle_closed [T2Space S] {a : C(Ann,Q)} (ha : IsClosedEmbedding a)
    (edge : ∀ u, includeQ (a (1,u)) = f (c u)) : IsClosedEmbedding c := by
  apply c.continuous.isClosedEmbedding
  intro u v e
  have h := (edge u).trans ((congrArg f e).trans (edge v).symm)
  exact (Prod.mk.inj (ha.injective (embed_Q.injective h))).2

/-- Topological realization, including the based subgroups with the
old-circle basepoint and the explicit access paths along the annuli. -/
theorem surfaces_with_bands (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ ClosedOriented 2 S ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsClosedEmbedding f ∧ HasBicollar f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (c : C(Cycle,S)) (a : C(Ann,Q)) (H : oldCircle.Homotopy (f.comp c)),
          IsClosedEmbedding c ∧ IsClosedEmbedding a ∧ (∀ z, H z = includeQ (a z)) ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∀ n : ℤ, ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
            (∀ x, b (shrink x) = includedBand n x) ∧
            (∀ z, b (outer z) = includeQ (a z)) ∧
            (∀ u, b (rim u) = f (c u)) ∧ b ⁻¹' range f = range rim) ∧
          let K := surfaceImage f (c 0) (accessPath H)
          K ≤ detector.ker ∧
          (∀ n : ℤ, coreN n ^ 2 ∈ K ∧ reverseLabel K (label K (coreN n)) =
            label K (coreN n) ∧ label K (coreN n) ≠ label K 1) ∧
          Function.Injective (fun n : ℤ => label K (coreN n)) := by
  obtain _|d := g
  · omega
  by_cases hd : d = 0
  · subst d
    exact ⟨Tor,inferInstance,inferInstance,inferInstance,inferInstance,
      External.torus_surface.1,External.torus_surface.2,
      torusMap,torus_closed,torus_bicollar,torus_nonseparating,torus_pi_injective,
      ⟨torusLift,torus_lift_closed,torus_projection,torus_split⟩,
      torusCircle,elbow,torusTrace,circle_closed elbow_emb elbow_end,elbow_emb,fun _ => rfl,
      circle_essential torusTrace,torus_bands,torusGroup_kernel,torus_labels⟩
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  refine ⟨↥(sheets d),inferInstance,inferInstance,inferInstance,
    isPathConnected_iff_pathConnectedSpace.mp (sheets_connected pos),sheets_oriented pos,
    sheets_genus pos,inclusion d,inclusion_closed d,inclusion_bicollar pos,?_,
    inclusion_pi_injective pos,⟨liftSheets d,sheets_lift_closed d,sheets_projection d,?_⟩,
    sheetCircle d,straight pos,sheetTrace pos,circle_closed (straight_emb pos) (straight_end pos),
    straight_emb pos,fun _ => rfl,circle_essential (sheetTrace pos),?_,
    sheetGroup_kernel pos,sheet_labels pos⟩
  · rw [inclusion_range]
    exact sheets_nonseparating pos
  · rw [inclusion_range]
    exact sheets_split d
  · simp only [inclusion_range]
    exact sheet_bands pos

end SurfaceConcordance.GraphBuild.Cyclic
