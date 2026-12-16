module

public import Brunnian.Partner.Packing
public import Brunnian.Partner.SphereBodies

/-! # Product charts for the two standard pieces and the separating seam -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits.Stereo SphericalCharts
namespace Packing

variable {X Y A B : Region} {m n k j : ℕ} {z : V}

theorem prod_chart (h : m+n ≤ 10) (h' : k+j ≤ 10)
    (ha : X ⊆ plane m) (hb : Y ⊆ plane n) (hc : A ⊆ plane k) (hd : B ⊆ plane j)
    (hx : ModeledAt X A (left m z)) (hy : ModeledAt Y B (right m z)) :
    ModeledAt (prod m X Y) (prod k A B) z := by
  obtain ⟨U₁,U₂,hu₁,hu₂,hx,f,hf⟩ := hx
  obtain ⟨W₁,W₂,hw₁,hw₂,hy,g,hg⟩ := hy
  refine ⟨_,_,prod_open m hu₁ hw₁,prod_open k hu₂ hw₂,⟨hx,hy⟩,?_⟩
  rw [← prod_inter,← prod_inter]
  exact ⟨_,change_diff h h' (inter_subset_left.trans ha) (inter_subset_left.trans hb)
    (inter_subset_left.trans hc) (inter_subset_left.trans hd) hf hg⟩

theorem disk_sphere (hm : 1 ≤ m) (h : m+(n+1) ≤ 10) :
    ManifoldDim (m+n) (prod m (disk m) (sphere n)) := by
  refine ⟨by omega,by omega,fun z hz => ?_⟩
  have f := (manifold_disk hm (by omega)).2.2 _ hz.1
  have g := ((interior_sphere (n := n) (by omega)).ge hz.2).2
  rw [← prod_half hm n]
  exact prod_chart h (by omega) (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h => h.1) Subset.rfl f g

theorem sphere_sphere (hm : 1 ≤ m) (h : (m+1)+(n+1) ≤ 10) :
    ManifoldDim (m+n) (prod (m+1) (sphere m) (sphere n)) := by
  apply of_inside (by omega) (by omega)
  apply Subset.antisymm inside_subset
  intro z hz
  have f := ((interior_sphere (n := m) (by omega)).ge hz.1).2
  have g := ((interior_sphere (n := n) (by omega)).ge hz.2).2
  refine ⟨hz,?_⟩
  rw [← prod_planes m n]
  exact prod_chart h (by omega) (fun _ h => h.1) (fun _ h => h.1)
    Subset.rfl Subset.rfl f g

theorem left_sq (z : V) : squareSum 0 2 (left 2 z) = squareSum 0 2 z := by
  rw [squareSum02,squareSum02]
  rfl

theorem right_sq (z : V) : squareSum 0 3 (right 2 z) = squareSum 2 5 z := by
  rw [sq3,squareSum25]
  rfl

theorem plane_eq (z : V) :
    left 2 z ∈ plane 2 ∧ right 2 z ∈ plane 3 ↔ z ∈ plane 5 :=
  Set.ext_iff.mp (prod_planes 2 3) z

theorem prod_handle : prod 2 (sphere 1) (disk 3) = handle := by
  ext z
  change (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) = 1) ∧
    (right 2 z ∈ plane 3 ∧ squareSum 0 3 (right 2 z) ≤ 1) ↔ z ∈ plane 5 ∧ _
  rw [left_sq,right_sq,← plane_eq]
  tauto

theorem prod_cap : prod 2 (disk 2) (sphere 2) = cap := by
  ext z
  change (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) ≤ 1) ∧
    (right 2 z ∈ plane 3 ∧ squareSum 0 3 (right 2 z) = 1) ↔ z ∈ plane 5 ∧ _
  rw [left_sq,right_sq,← plane_eq]
  tauto

theorem prod_seam : prod 2 (sphere 1) (sphere 2) = seam := by
  ext z
  change (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) = 1) ∧
    (right 2 z ∈ plane 3 ∧ squareSum 0 3 (right 2 z) = 1) ↔ z ∈ plane 5 ∧ _
  rw [left_sq,right_sq,← plane_eq]
  tauto

end Packing

open Packing

theorem manifold_cap : ManifoldDim 4 cap := by
  rw [← prod_cap]
  exact disk_sphere (m := 2) (n := 2) (by decide) (by decide)

theorem manifold_handle : ManifoldDim 4 handle := by
  rw [← prod_handle]
  have d := swap_diff (m := 3) (n := 2) (X := disk 3) (Y := sphere 1)
    (by decide) (fun _ h => h.1) (fun _ h => h.1)
  exact d.manifoldDim (disk_sphere (m := 3) (n := 1) (by decide) (by decide))

theorem manifold_seam : ManifoldDim 3 seam := by
  rw [← prod_seam]
  exact sphere_sphere (m := 1) (n := 2) (by decide) (by decide)

theorem model_handle : ∃ H : Four, H.pts = handle := by
  apply body_of_path manifold_handle
  rw [← prod_handle]
  exact prod_connected (n := 3) (by decide) (fun _ h => h.1) (fun _ h => h.1)
    (path_sphere (by decide) (by decide)) (path_disk _)

theorem model_cap : ∃ H : Four, H.pts = cap := by
  apply body_of_path manifold_cap
  rw [← prod_cap]
  exact prod_connected (n := 3) (by decide) (fun _ h => h.1) (fun _ h => h.1)
    (path_disk _) (path_sphere (by decide) (by decide))

theorem model_seam : ∃ D : Body 3, D.pts = seam := by
  apply body_of_path manifold_seam
  rw [← prod_seam]
  exact prod_connected (n := 3) (by decide) (fun _ h => h.1) (fun _ h => h.1)
    (path_sphere (by decide) (by decide)) (path_sphere (by decide) (by decide))

end Brunnian

