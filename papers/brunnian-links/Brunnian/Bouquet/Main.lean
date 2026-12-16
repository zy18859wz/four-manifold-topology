module

public import Brunnian.Bouquet.Deformation
public import Brunnian.Bouquet.GraphWedge
public import Brunnian.Bouquet.Skeleton

/-!
# Homotopy type of an unlink complement

For each positive number m of components we obtain m circles and
m - 1 spheres of dimension n + 1. The parallel-sphere calculation
uses no external theorem. Only the passage from an arbitrary smooth
unlink to that model uses the classical disk theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Function ContinuousMap Appendix
open scoped unitInterval OnePoint

variable {n m : ℕ}

theorem cluster_join (z : Cluster n m) : Joined z (clusterBase n m) := by
  obtain ⟨w,rfl⟩ := (barHomeo n m).surjective z
  rcases bars_cases w with rfl|⟨i,v,rfl⟩
  · exact ⟨Path.refl _⟩
  have hr : 1 < Module.rank ℝ (E (n+1+1)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n+1+1 by omega)
  let _ : PathConnectedSpace (S (n+1)) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 zero_le_one)
  let f := (barHomeo n m) ∘ (vertical (m := m) n i) ∘ (onePointSphere n).symm
  have hf : Continuous f := (barHomeo n m).continuous.comp
    ((vertical n i).continuous.comp (onePointSphere n).symm.continuous)
  let p := PathConnectedSpace.somePath (onePointSphere n v) (onePointSphere n ∞)
  refine ⟨(p.map hf).cast ?_ ?_⟩ <;> simp only [f,comp_apply,Homeomorph.symm_apply_apply,
    vertical_infty,barHomeo_common]

theorem skeleton_wedge (n : ℕ) (hm : 0 < m) :
    Nonempty (↥(skeleton n m) ≃ₕ Wedge (clusterBase n m) (Fin m)) := by
  let _ : CompactSpace (Cluster n m) := (barHomeo n m).compactSpace
  exact (axisGraph n hm).wedge (clusterBase n m)
    (fun _ => (cluster_join _).somePath) (fun _ => (cluster_join _).somePath)

theorem outside_wedge (n : ℕ) (hm : 0 < m) :
    Nonempty (↥(outside n m) ≃ₕ Wedge (clusterBase n m) (Fin m)) := by
  obtain ⟨w⟩ := skeleton_wedge n hm
  exact ⟨(retractEquiv n hm).trans w⟩

theorem parallel_wedge (n : ℕ) (hm : 0 < m) :
    Nonempty ((roundLink n m).Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) := by
  obtain ⟨w⟩ := outside_wedge n hm
  exact ⟨(outside_equiv n m).symm.toHomotopyEquiv.trans w⟩

variable {L U : Link n m}

theorem wedge_of_pair (disks : FiniteDiskTheorem) (hm : 0 < m) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    Nonempty (L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) := by
  obtain ⟨k⟩ := outside_of_pair disks hU e he
  obtain ⟨w⟩ := outside_wedge n hm
  exact ⟨k.toHomotopyEquiv.trans w⟩

theorem unlink_wedge (disks : FiniteDiskTheorem) (hm : 0 < m) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) :
    Nonempty (L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) := by
  obtain ⟨k⟩ := outside_homeo disks hU ht
  obtain ⟨w⟩ := outside_wedge n hm
  exact ⟨k.toHomotopyEquiv.trans w⟩

end Brunnian.Bouquet
