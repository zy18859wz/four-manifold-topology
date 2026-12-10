import EmbeddedSurfaces.Geometry.SeedDiskHistory
import Mathlib.Data.List.Perm.Basic

/-! A freely chosen disk can be exposed as the last attachment in the
same parametrized smooth surface. This equality permits the use of its
torus basepoint for a terminal group presentation. -/
noncomputable section
open Set
namespace EmbeddedSurfaces.Geometry.Rim.Bare
open scoped Manifold ContDiff
variable {X S : Type} [TopologicalSpace S] [ChartedSpace (Euclid 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace X] [ChartedSpace (Euclid 4) X] [IsManifold (𝓡 4) ∞ X]

omit [TopologicalSpace S] [ChartedSpace (Euclid 2) S] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] in
private theorem replace_congr_at {f h : S → X} {s : S} (e : f s = h s)
    (B : BlockChart X) (k : LongArc) : replace f B k s = replace h B k s := by
  classical simp only [replace, read, e]

theorem disjoint_commute (f : S → X) (A B : BlockChart X) (k j : LongArc)
    (hA : A.source = univ) (hB : B.source = univ) (d : Disjoint A.target B.target) :
    replace (replace f A k) B j = replace (replace f B j) A k := by
  funext s
  by_cases ha : f s ∈ A.target
  · have hb := Set.disjoint_left.mp d ha
    have ea : replace f A k s ∈ A.target := (Set.ext_iff.mp (preimage_after f A k hA) s).mpr ha
    rw [off_block _ _ _ (Set.disjoint_left.mp d ea), replace_congr_at (off_block f B j hb) A k]
  · by_cases hb : f s ∈ B.target
    · have eb : replace f B j s ∈ B.target := (Set.ext_iff.mp (preimage_after f B j hB) s).mpr hb
      rw [off_block _ A k (fun h => Set.disjoint_left.mp d h eb), replace_congr_at (off_block f A k ha) B j]
    · rw [replace_congr_at (off_block f A k ha) B j, replace_congr_at (off_block f B j hb) A k,
          off_block f A k ha, off_block f B j hb]
end EmbeddedSurfaces.Geometry.Rim.Bare

namespace EmbeddedSurfaces.Geometry.Seed.DiskHistory
open Rim DiskChart OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin g → LongArc)

theorem order_independent {l m : List (Fin g)} (h : l.Perm m) :
    stage p L arcs l = stage p L arcs m := by
  unfold stage Bare.iterate
  apply h.foldl_eq'
  intro i _ j _ f
  by_cases e : i = j
  · subst j; rfl
  · exact Bare.disjoint_commute f _ _ _ _ (block_full i p L) (block_full j p L) (disjoint_targets i p L e)

private abbrev others (i : Fin g) := (List.finRange g).erase i
private theorem distinct (i : Fin g) : (others i).Nodup := (List.nodup_finRange g).erase _
private theorem fresh (i : Fin g) : i ∉ others i := (List.nodup_finRange g).not_mem_erase

theorem expose (i : Fin g) : stage p L arcs (others i ++ [i]) = preliminary p L arcs := by
  apply order_independent
  exact (List.perm_append_comm.trans (List.perm_cons_erase (List.mem_finRange i)).symm)

variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
private abbrev lastChart (i : Fin g) :=  next p L arcs o v (others i) (distinct i) i (fresh i)

/-- Identity in the round ambient space from the complement calculated by
performing the chosen disk last to the complement of the fixed full map. -/
def terminalComplement (i : Fin g) :
    OpenComplement ((lastChart p L arcs o v i).replaceMap (arcs i)) ≃ₜ OpenComplement (preliminary p L arcs) :=
  Homeomorph.setCongr (congrArg (fun f : surface g → StandardSphere 4 => (range f)ᶜ)
    ((next_map p L arcs o v _ (distinct i) i (fresh i)).trans (expose p L arcs i)))

/-- For each index the one common-meridian splitting calculates the group of
the very same terminal complement, at that disk's declared point. -/
def terminalGroup (i : Fin g) (s : Cutoff (arcs i)) :=
  let E := terminalComplement p L arcs o v i
  (RimIncidence.loopEquiv E.toHomotopyEquiv (s.localPoint (lastChart p L arcs o v i)).val).symm.trans
    (group_step p L arcs o v (others i) (distinct i) i (fresh i) s)

end EmbeddedSurfaces.Geometry.Seed.DiskHistory
