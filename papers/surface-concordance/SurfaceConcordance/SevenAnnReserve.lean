import SurfaceConcordance.GraphSixReserve
import SurfaceConcordance.SevenAnnElbow
import SurfaceConcordance.SevenAnnStraight

/-! The all-genera construction with a full embedded transverse interval
on the same annulus that was used in the based and lifting calculations. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius rim)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem torus_disjoint_V : Disjoint (range includeV) (range torusMap) := by
  rw [disjoint_left]
  rintro _ ⟨v,rfl⟩ ⟨x,e⟩
  obtain ⟨t,h⟩ := torus_fold x
  obtain ⟨a,ha,_⟩ := (attach.cross (c₀ x.1,t) v).mp (h.symm.trans (congrArg fold e))
  exact seam_out a ⟨x.1,(congrArg (fun q : Q => q.1) ha).symm⟩

theorem sheets_disjoint_V {d : ℕ} (hd : 0 < d) : Disjoint (range includeV) (sheets d) := by
  rw [disjoint_left]
  rintro _ ⟨v,rfl⟩ hv
  exact over_V_free hd (v:=v) rfl hv

/-- Strengthening of `reserved_surfaces`. Both the thickening and the
avoidance statements concern the selected surface and extension. -/
theorem wide_reserved_surfaces (g : ℕ) (hg : 0 < g) :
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
          WideAnn a (range f) ∧ Disjoint (range includeV) (range f) ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∃ (s : S) (Z : Set N), IsClosed Z ∧ f s ∈ interior Z ∧
            Disjoint (range includeV ∪ range (includeQ.comp a)) Z) ∧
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
      elbow_wide,torus_disjoint_V,circle_essential torusTrace,torus_reserve,torus_bands,torusGroup_kernel,torus_labels⟩
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  refine ⟨↥(sheets d),inferInstance,inferInstance,inferInstance,
    isPathConnected_iff_pathConnectedSpace.mp (sheets_connected pos),sheets_oriented pos,
    sheets_genus pos,inclusion d,inclusion_closed d,inclusion_bicollar pos,?_,
    inclusion_pi_injective pos,⟨liftSheets d,sheets_lift_closed d,sheets_projection d,?_⟩,
    sheetCircle d,straight pos,sheetTrace pos,circle_closed (straight_emb pos) (straight_end pos),
    straight_emb pos,fun _ => rfl,?_,?_,circle_essential (sheetTrace pos),sheet_reserve pos,?_,
    sheetGroup_kernel pos,sheet_labels pos⟩
  · rw [inclusion_range]
    exact sheets_nonseparating pos
  · rw [inclusion_range]
    exact sheets_split d
  · rw [inclusion_range]
    exact straight_wide pos
  · rw [inclusion_range]
    exact sheets_disjoint_V pos
  · simp only [inclusion_range]
    exact sheet_bands pos

end SurfaceConcordance.GraphBuild.Cyclic
