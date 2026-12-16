module

public import Brunnian.StandardSphere.Disk
public import Brunnian.Partner.DiskEdges
public import Brunnian.Euclidean.Transfer

/-!
# The Euclidean closed ball

Use the actual closed ball with its subspace topology. Smoothness up
to a boundary is tested by smooth local extensions in the Euclidean
coordinates. Interior open sets carry their usual manifold charts.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix Set Function Topology TopologicalSpace Manifold
open StandardSphere (pad trim trim_pad pad_trim pad_disk pad_boundary pad_plane pad_embedding)
open scoped ContDiff Manifold

/-- The domain of a closed disk in Euclidean coordinates. -/
abbrev closed (n : ℕ) : Set (E n) := Metric.closedBall 0 1

abbrev B (n : ℕ) := ↥(closed n)

def face (n : ℕ) : Set (B n) := {x | x.val ∈ Metric.sphere (0 : E n) 1}

variable {n m : ℕ} {ι : Type}

def point (x : B n) : V := pad n x.val

theorem point_embedding (hn : n ≤ 10) : IsEmbedding (@point n) :=
  (pad_embedding hn).comp IsEmbedding.subtypeVal

theorem point_inj (hn : n ≤ 10) : Injective (@point n) := (point_embedding hn).injective

theorem full (hn : n ≤ 10) : range (@point n) = disk n := by
  change range (pad n ∘ (Subtype.val : B n → E n)) = _
  rw [range_comp,Subtype.range_coe,pad_disk hn]

theorem point_mem (hn : n ≤ 10) (x : B n) : point x ∈ disk n :=
  (full hn).le (mem_range_self x)

@[simp] theorem trim_point (hn : n ≤ 10) (x : B n) : trim hn (point x) = x.val := trim_pad hn _

theorem face_image (hn : n < 10) : point '' face (n+1) = sphere n := by
  rw [← pad_boundary hn]
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,Metric.sphere_subset_closedBall hx⟩,hx,rfl⟩

theorem point_face (hn : n < 10) (x : B (n+1)) : point x ∈ sphere n ↔ x ∈ face (n+1) := by
  rw [← face_image hn,(point_inj hn).mem_set_image]

theorem open_image (hn : n ≤ 10) : pad n '' Metric.ball 0 1 = inside n (disk n) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at hx
    refine inside_disk_iff.mpr ⟨pad_plane _,?_⟩
    rw [← StandardSphere.norm_sq_trim hn,trim_pad]
    simpa using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hx
  · intro x hx
    obtain ⟨hp,h⟩ := inside_disk_iff.mp hx
    refine ⟨trim hn x,?_,pad_trim hn hp⟩
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      StandardSphere.norm_sq_trim,one_pow]
    exact h

theorem image_subset (hn : n ≤ 10) (D : Set (B n)) : point '' D ⊆ disk n :=
  (image_subset_range _ _).trans (full hn).le

theorem image_preimage (hn : n ≤ 10) {X : Region} (h : X ⊆ disk n) :
    point '' (@point n ⁻¹' X) = X := by
  rw [image_preimage_eq_inter_range,full hn,inter_eq_left.mpr h]

def marks (L : ι → Set (B n)) (i : ι) : Region := point '' L i

def pull (n : ℕ) (L : ι → Region) (i : ι) : Set (B n) := point ⁻¹' L i

theorem marks_pull (hn : n ≤ 10) {L : ι → Region} (h : ∀ i, L i ⊆ disk n) :
    marks (pull n L) = L := funext fun i => image_preimage hn (h i)

theorem pull_marks (hn : n ≤ 10) (L : ι → Set (B n)) : pull n (marks L) = L :=
  funext fun i => (point_inj hn).preimage_image (L i)

theorem mark_iff (hm : m ≤ 10) {a : V → V} {f : B n → B m}
    (h : ∀ x, a (point x) = point (f x)) (D : Set (B n)) (F : Set (B m)) :
    f '' D = F ↔ a '' (point '' D) = point '' F := by
  rw [← image_comp,show a ∘ point = point ∘ f from funext h,image_comp]
  exact (point_inj hm).image_injective.eq_iff.symm

/-- Zero-padding realizes Euclidean space as a coordinate plane. -/
def model (hn : n ≤ 10) : Euclidean.Realization (𝓡 n) (E n) (plane n) where
  c := pad n
  emb := pad_embedding hn
  image := (range_eq_iff _ _).mpr ⟨pad_plane,fun _ hx => ⟨_,pad_trim hn hx⟩⟩
  smooth := (pad n).contDiff.contMDiff
  retract _ := ⟨univ,isOpen_univ,trivial,trim hn,(trim hn).contDiff.contMDiff.contMDiffOn,
    fun y _ => trim_pad hn y⟩

def openModel (hn : n ≤ 10) (U : Opens (E n)) :
    Euclidean.Realization (𝓡 n) U (pad n '' (U : Set (E n))) :=
  (model hn).restrict U

end Brunnian.StandardDisk
