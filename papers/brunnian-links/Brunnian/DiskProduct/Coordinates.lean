module

public import Brunnian.DiskProduct.Planar
public import Brunnian.Relative.Parallel
public import Brunnian.Partner.Models

/-!
# From the complex product disk to the rounded four-ball

The four coordinates of the project are the real and imaginary parts
of the two complex coordinates. In these coordinates the smooth
rounding of the disk product sends the two outer faces exactly onto
the boundary sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative KnotUnits Stereo Topology
open scoped ContDiff

def coord (z : ℂ) : ℝ × ℝ := (z.re,z.im)
def pair (x y : ℂ) := pt x.re x.im y.re y.im 0
def fst (p : V) := Complex.mk (p 0) (p 1)
def snd (p : V) := Complex.mk (p 2) (p 3)

theorem coord_injective : Injective coord := fun _ _ e =>
  Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem norm_square (z : ℂ) : ‖z‖^2 = Fibers.norm2 (coord z) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [coord,Fibers.norm2,sq]

theorem unpack {p : V} (hp : p ∈ plane 4) : pair (fst p) (snd p) = p := unpack4 hp
theorem fst_pair (x y : ℂ) : fst (pair x y) = x := rfl
theorem snd_pair (x y : ℂ) : snd (pair x y) = y := rfl

theorem pair_injective {x y z w : ℂ} (h : pair x y = pair z w) : x = z ∧ y = w :=
  ⟨congrArg fst h,congrArg snd h⟩

theorem pair_continuous : Continuous (fun z : ℂ × ℂ => pair z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [pair,pt]
  split_ifs <;> fun_prop

theorem block_iff {p : V} :
    p ∈ block ↔ p ∈ plane 4 ∧ ‖fst p‖ ≤ 1 ∧ ‖snd p‖ ≤ 1 := by
  have e (z : ℂ) : ‖z‖ ≤ 1 ↔ Fibers.norm2 (coord z) ≤ 1 := by
    rw [← norm_square]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  rw [Fibers.block_iff,e,e]
  rfl

theorem fst_eq (p : V) : squareSum 0 2 p = ‖fst p‖^2 := by rw [norm_square,squareSum02];rfl

theorem snd_eq (p : V) : squareSum 2 4 p = ‖snd p‖^2 := by
  rw [norm_square]
  norm_num [squareSum,Fin.sum_univ_succ,Fibers.norm2,coord,snd]

theorem unit_square (z : ℂ) : ‖z‖^2 = 1 ↔ ‖z‖ = 1 := by
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; rw [h,one_pow]

theorem rounded_boundary {p : V} (hp : p ∈ block) :
    Fibers.round p ∈ sphere 3 ↔ ‖fst p‖ = 1 ∨ ‖snd p‖ = 1 := by
  rw [Fibers.boundary hp,← unit_square,← unit_square (snd p),norm_square,norm_square]
  rfl

theorem on_equator {f : V → V} (h : IsDiff f (disk 4) plus)
    {z : V} (hz : z ∈ disk 4) : f z ∈ Relative.equator ↔ z ∈ sphere 3 := by
  have e : f '' sphere 3 = Relative.equator := by
    rw [← standard_disks.edge4,← boundary_plus standard_disks]
    exact h.image_edge 4
  rw [← e]
  exact ⟨fun ⟨x,hx,hxz⟩ => h.inj ⟨hx.1,hx.2.le⟩ hz hxz ▸ hx,fun a => ⟨z,a,rfl⟩⟩

namespace Holes
variable {ι : Type} (H : Holes ι)

def pack : C(H.R × Disk,V) :=
  ⟨fun p => pair p.1.val p.2.val,
    pair_continuous.comp (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)⟩

theorem pack_mem (p : H.R × Disk) : H.pack p ∈ block := by
  refine block_iff.mpr ⟨pt_plane4 _ _ _ _,(H.mem_R.mp p.1.property).1,?_⟩
  exact (show ‖p.2.val‖ ≤ 1 from by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property)

theorem pack_injective : Injective H.pack := fun _ _ h =>
  Prod.ext (Subtype.ext (pair_injective h).1) (Subtype.ext (pair_injective h).2)

def rounded : C(H.R × Disk,V) :=
  ⟨fun p => Fibers.round (H.pack p),
    Fibers.smooth_round.continuousOn.comp_continuous H.pack.continuous H.pack_mem⟩

theorem rounded_mem (p : H.R × Disk) : H.rounded p ∈ disk 4 :=
  Fibers.maps_round (H.pack_mem p)

theorem rounded_injective : Injective H.rounded :=
  fun _ _ e => H.pack_injective (Fibers.undo.injOn (H.pack_mem _) (H.pack_mem _) e)

theorem face (p : H.R × Disk) :
    H.rounded p ∈ sphere 3 ↔ p.1 ∈ H.outer ∨ ‖p.2.val‖ = 1 :=
  rounded_boundary (H.pack_mem p)

theorem closed_embedding : IsClosedEmbedding H.rounded := by
  let _ : CompactSpace H.R := isCompact_iff_compactSpace.mp H.compact
  exact H.rounded.continuous.isClosedEmbedding H.rounded_injective

end Holes
end Brunnian.DiskProduct
