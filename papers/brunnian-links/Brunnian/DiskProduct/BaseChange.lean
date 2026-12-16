module

public import Brunnian.DiskProduct.Connected
public import Brunnian.DiskProduct.Turn
public import Brunnian.Atlas.Loops

/-!
# Removing the restriction on basepoints

Path connectedness and naturality in the fundamental groupoid propagate
the calculations at the outer corner to every basepoint of each space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function FundamentalGroup Classifying

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X}

theorem boundary_any [PathConnectedSpace X] (hb : B.Nonempty) (p : P B) :
    Bijective (map (boundary B) p) := by
  let _ := connected_P B
  obtain ⟨x,h⟩ := hb
  exact (Matched.base (boundary B) _ p).properties.2.1.mp (boundary_iso h 1)

theorem project_any [PathConnectedSpace X] (hb : B.Nonempty) (p : P B) :
    Bijective (map (project B) p) := by
  let _ := connected_P B
  obtain ⟨x,h⟩ := hb
  exact (Matched.base (project B) _ p).properties.2.1.mp (project_iso h 1)

theorem kernel_any [PathConnectedSpace X] (hb : B.Nonempty) (x : X) (c : Circle) :
    (map (first B) (x,c)).ker = (map (fiber x) c).range := by
  rw [← projection_kernel]
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← project_first B,
    ← (project_any hb (first B (x,c))).injective.eq_iff (a := map (first B) (x,c) g),
    map_one]
  exact Iff.rfl

theorem Double.any_iso [PathConnectedSpace X] (D : Double B Y) (a : X × Disk) :
    Bijective (map D.north a) ∧ Bijective (map D.south a) := by
  let _ : ContractibleSpace Disk := disk_contractible
  have h := D.both_iso a.1 1
  exact ⟨(Matched.base D.north _ a).properties.2.1.mp h.1,
    (Matched.base D.south _ a).properties.2.1.mp h.2⟩

namespace Holes

variable {ι : Type} [Finite ι] (H : Holes ι)

theorem exterior_groups :
    (∀ a, Surjective (map (first H.outer) a)) ∧
    (∀ x c, (map (first H.outer) (x,c)).ker = (map (fiber x) c).range) ∧
    (∀ x (t : ℝ), (map (first H.outer) (x,polar t)).ker = Subgroup.zpowers (cls (vertical x t))) ∧
    (∀ p, Bijective (map (boundary H.outer) p)) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp H.path_connected
  have u : H.outer.Nonempty := ⟨_,H.point_mem 1⟩
  exact ⟨surjective_first _,kernel_any u,fun x t => (kernel_any u x _).trans
    (fiber_range x t),boundary_any u⟩

theorem double_groups (D : Double H.outer Y) (p : H.R × Disk) :
    Bijective (map D.north p) ∧ Bijective (map D.south p) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp H.path_connected
  exact D.any_iso p

end Holes
end Brunnian.DiskProduct
