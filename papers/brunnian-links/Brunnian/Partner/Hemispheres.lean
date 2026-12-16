module

public import Brunnian.Partner.ProductSphere

/-! # Cutting the sphere in a product into two marked disks -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits.Stereo

namespace SphericalCharts

def hemisphere (m : Fin 10) (a : ℝ) := {x ∈ sphere m.val | 0 ≤ a*x m}

variable {m : Fin 10} {a : ℝ} {x : V}

theorem hemi_patch (h : x ∈ hemisphere m a) : x ∈ sphere m.val ∩ patch m a :=
  ⟨h.1,add_pos_of_pos_of_nonneg one_pos h.2⟩

theorem lift_chart (m : Fin 10) (ha : a^2 = 1) :
    IsDiff (lift m a) (plane m.val) (sphere m.val ∩ patch m a) := by
  have l := lift_maps m ha
  exact ⟨⟨l,.of_contDiff (smooth_lift _ _),project m a,fun _ hx => project_lift ha hx,
    (smooth_project _ _).mono (l.image_subset.trans inter_subset_right)⟩,
    fun _ hy => ⟨_,project_maps m a hy,lift_project ha hy⟩⟩

theorem lift_signed (m : Fin 10) (ha : a^2 = 1) (x : V) :
    a * lift m a x m = ht (scale m x) := by
  simp only [lift,↓reduceIte,← mul_assoc,← sq,ha,one_mul]

theorem lift_nonneg (m : Fin 10) (ha : a^2 = 1) (x : V) :
    0 ≤ a * lift m a x m ↔ scale m x ≤ 1 := by
  have h := add_pos_of_pos_of_nonneg one_pos (pos m x)
  rw [lift_signed m ha,ht,le_div_iff₀ h,zero_mul,sub_nonneg]

theorem lift_pos (m : Fin 10) (ha : a^2 = 1) (x : V) :
    0 < a * lift m a x m ↔ scale m x < 1 := by
  have h := add_pos_of_pos_of_nonneg one_pos (pos m x)
  rw [lift_signed m ha,ht,lt_div_iff₀ h,zero_mul,sub_pos]

theorem hemi_chart (m : Fin 10) (ha : a^2 = 1) :
    IsDiff (lift m a) (disk m.val) (hemisphere m a) := by
  refine ⟨(lift_chart m ha).toIsEmb.restrict (fun _ h => h.1) ?_,?_⟩
  · intro x hx
    exact ⟨(lift_maps m ha hx.1).1,(lift_nonneg m ha x).mpr hx.2⟩
  · intro x hx
    have e := lift_project ha (hemi_patch hx)
    exact ⟨_,⟨project_maps m a (hemi_patch hx),(lift_nonneg m ha _).mp
      (by rw [e]; exact hx.2)⟩,e⟩

theorem lift_equator {b : ℝ} (h : scale m x = 1) : lift m a x = lift m b x := by
  funext i
  simp [lift,h,ht]

end SphericalCharts

open SphericalCharts Packing

namespace ProductSphere

def tube (a : ℝ) := change 2 2 id (lift 3 a)
def piece (a : ℝ) := prod 2 (sphere 1) (hemisphere 3 a)

variable {a : ℝ} {z : V}

theorem left_tube (a : ℝ) (z : V) : left 2 (tube a z) = left 2 z :=
  fst_pair (fst_plane _ _)

theorem right_tube (ha : a^2 = 1) (hz : z ∈ cylinder) :
    right 2 (tube a z) = lift 3 a (right 2 z) :=
  snd_pair (lift_maps 3 ha (prodCylinder.ge hz).2).1.1 (by decide)

theorem wide (ha : a^2 = 1) : IsEmb (tube a) cylinder product13 := by
  rw [← prodCylinder,← prod13]
  have h := change_diff (X := sphere 1) (Y := plane 3) (A := sphere 1)
    (B := sphere 3 ∩ patch 3 a) (m := 2) (n := 3) (k := 2) (j := 4)
    (by decide) (by decide) (fun _ h => h.1) Subset.rfl (fun _ h => h.1)
    (fun _ h => h.1.1) (IsDiff.id (sphere 1)) (lift_chart 3 ha)
  exact h.toIsEmb.restrict Subset.rfl (fun _ hz => ⟨(h.maps hz).1,(h.maps hz).2.1⟩)

theorem closed_piece (ha : a^2 = 1) : IsDiff (tube a) handle (piece a) := by
  rw [← prod_handle]
  exact change_diff (m := 2) (n := 3) (k := 2) (j := 4)
    (by decide) (by decide) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h => h.1.1) (IsDiff.id (sphere 1)) (hemi_chart 3 ha)

theorem closed_emb (ha : a^2 = 1) : IsEmb (tube a) handle (int4 product13) := by
  rw [inside_prod13]
  exact (wide ha).restrict (fun _ h => ⟨h.1,h.2.1⟩)
    (fun _ h => (wide ha).maps ⟨h.1,h.2.1⟩)

theorem open_handle : prod 2 (sphere 1) (inside 3 (disk 3)) = int4 handle := by
  have e := edge_handle sphere4_interior
  ext z
  constructor
  · intro hz
    have x : z ∈ handle := prod_handle.le ⟨hz.1,hz.2.1⟩
    by_contra h
    have b := prod_seam.ge (e.le ⟨x,h⟩)
    exact (inside_disk_iff.mp hz.2).2.ne b.2.2
  · intro hz
    have x := prod_handle.ge hz.1
    refine ⟨x.1,inside_disk_iff.mpr ⟨x.2.1,x.2.2.lt_of_ne ?_⟩⟩
    intro k
    exact (e.ge (prod_seam.le ⟨x.1,x.2.1,k⟩)).2 hz

theorem interior_iff (hz : z ∈ handle) :
    z ∈ int4 handle ↔ 0 < right 2 (tube 1 z) 3 := by
  have h := prod_handle.ge hz
  rw [← open_handle,right_tube (by norm_num) ⟨hz.1,hz.2.1⟩]
  have e := lift_pos 3 (a := 1) (by norm_num) (right 2 z)
  rw [one_mul] at e
  rw [e]
  exact ⟨fun b => (inside_disk_iff.mp b.2).2,
    fun b => ⟨h.1,inside_disk_iff.mpr ⟨h.2.1,b⟩⟩⟩

theorem exterior : IsDiff (tube (-1)) handle (product13 \ tube 1 '' int4 handle) := by
  suffices e : product13 \ tube 1 '' int4 handle = piece (-1) by
    rw [e]
    exact closed_piece (by norm_num)
  ext z
  constructor
  · rintro ⟨hz,h⟩
    have x := prod13.ge hz
    refine ⟨x.1,x.2,?_⟩
    by_contra! q
    have g : 0 < right 2 z 3 := by linarith
    obtain ⟨y,hy,rfl⟩ := (closed_piece (a := 1) (by norm_num)).onto
      (show z ∈ piece 1 from ⟨x.1,x.2,by linarith⟩)
    exact h ⟨_,(interior_iff hy).mpr g,rfl⟩
  · intro hz
    refine ⟨prod13.le ⟨hz.1,hz.2.1⟩,?_⟩
    rintro ⟨y,hy,rfl⟩
    linarith [(interior_iff hy.1).mp hy,hz.2.2]

theorem equator : EqOn (tube (-1)) (tube 1) seam := by
  intro z hz
  exact congrArg (pair 2 (left 2 z)) (lift_equator (m := 3) (prod_seam.ge hz).2.2)

end ProductSphere
end Brunnian
