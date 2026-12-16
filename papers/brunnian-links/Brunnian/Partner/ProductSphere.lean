module

public import Brunnian.Partner.Models

/-! # The product sphere and the open handle as embedded four-manifolds -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits.Stereo SphericalCharts
namespace Packing

theorem right_sq4 (z : V) : squareSum 0 4 (right 2 z) = squareSum 2 6 z := by
  rw [sq4]
  norm_num [squareSum,Fin.sum_univ_succ,right]
  ring

theorem prod13 : prod 2 (sphere 1) (sphere 3) = product13 := by
  ext z
  have e : left 2 z ∈ plane 2 ∧ right 2 z ∈ plane 4 ↔ z ∈ plane 6 :=
    Set.ext_iff.mp (prod_planes 2 4) z
  change (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) = 1) ∧
    (right 2 z ∈ plane 4 ∧ squareSum 0 4 (right 2 z) = 1) ↔ z ∈ plane 6 ∧ _
  rw [left_sq,right_sq4,← e]
  tauto

theorem prodCylinder : prod 2 (sphere 1) (plane 3) = cylinder := by
  ext z
  change (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) = 1) ∧
    right 2 z ∈ plane 3 ↔ z ∈ plane 5 ∧ _
  rw [left_sq,← plane_eq]
  tauto

theorem inside_prod13 : int4 product13 = product13 := by
  rw [← prod13]
  apply Subset.antisymm inside_subset
  intro z hz
  have f := ((interior_sphere (n := 1) (by decide)).ge hz.1).2
  have g := ((interior_sphere (n := 3) (by decide)).ge hz.2).2
  refine ⟨hz,?_⟩
  change ModeledAt _ (plane (1+3)) _
  rw [← prod_planes 1 3]
  exact prod_chart (m := 2) (n := 4) (by decide) (by decide)
    (fun _ h => h.1) (fun _ h => h.1) Subset.rfl Subset.rfl f g

theorem inside_cylinder : int4 cylinder = cylinder := by
  rw [← prodCylinder]
  apply Subset.antisymm inside_subset
  intro z hz
  have f := ((interior_sphere (n := 1) (by decide)).ge hz.1).2
  have g : ModeledAt (plane 3) (plane 3) (right 2 z) :=
    ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,id,.id _⟩
  refine ⟨hz,?_⟩
  change ModeledAt _ (plane (1+3)) _
  rw [← prod_planes 1 3]
  exact prod_chart (m := 2) (n := 3) (by decide) (by decide)
    (fun _ h => h.1) Subset.rfl Subset.rfl Subset.rfl f g

theorem compact_product13 : IsCompact product13 := by
  rw [← prod13,← prod_image (X := sphere 1) (Y := sphere 3) (m := 2) (n := 4)
    (by decide) (fun _ h => h.1) (fun _ h => h.1)]
  exact ((Relative.compact_sphere 1).prod (Relative.compact_sphere 3)).image
    (pair_smooth 2).continuous

theorem plane_contractible (n : ℕ) : ContractibleSpace ↥(plane n) := by
  have h : StarConvex ℝ (0 : V) (plane n) := by
    intro x hx a b _ _ _
    rw [smul_zero,zero_add]
    exact plane_smul hx _
  exact h.contractibleSpace ⟨0,fun _ _ => rfl⟩

end Packing
open Packing

theorem product_body : ∃ P : Four, P.pts = product13 ∧ P.Closed := by
  have h : IsPathConnected product13 := by
    rw [← prod13]
    exact prod_connected (n := 4) (by decide) (fun _ h => h.1) (fun _ h => h.1)
      (path_sphere (by decide) (by decide)) (path_sphere (by decide) (by decide))
  obtain ⟨P,e⟩ := body_of_path (of_inside (by decide) (by decide) inside_prod13) h
  exact ⟨P,e,by rw [Body.Compact,e]; exact compact_product13,
    by rw [e,edge,show inside 4 product13 = product13 from inside_prod13,sdiff_self]⟩

theorem cylinder_body : ∃ C : Four, C.pts = cylinder := by
  apply body_of_path (of_inside (by decide) (by decide) inside_cylinder)
  rw [← prodCylinder]
  exact prod_connected (n := 3) (by decide) (fun _ h => h.1) Subset.rfl
    (path_sphere (by decide) (by decide)) (path_plane 3)

end Brunnian
