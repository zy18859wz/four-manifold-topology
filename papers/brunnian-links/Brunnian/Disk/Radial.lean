module

public import Brunnian.Disk.Radius
public import Brunnian.Disk.Profile
public import Brunnian.Disk.Inside

/-!
# The punctured disk and the exterior of a closed subdisk

The same smooth change of squared normal radius yields a diffeomorphism
on the open part and a homotopy equivalence by inclusion for the part
retaining its inner face.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers ContinuousMap
open scoped ContDiff

theorem puncture_eq : aperture 0 = block \ core := by
  ext z
  exact ⟨fun h => ⟨h.1,(core_iff h.1).mpr h.2⟩,fun h => ⟨h.1,(core_iff h.1).mp h.2⟩⟩

theorem open_sub (R : ℝ) : aperture R ⊆ block := fun _ h => h.1

theorem open_sharp (R : ℝ) : aperture R ⊆ sharp R := fun _ h => ⟨h.1,h.2.le⟩

theorem sharp_sub {R : ℝ} (p : 0 < R) : sharp R ⊆ aperture 0 := fun _ h => ⟨h.1,p.trans_le h.2⟩

namespace Rise

variable (p : Rise) {t r : ℝ} {z : V}

def inflate (t : ℝ) (z : V) := normal (p.path t (fstSq z)) z
def deflate (z : V) := normal (p.g (fstSq z)) z

theorem inflate_start : EqOn (p.inflate 0) _root_.id (aperture 0) := by
  intro z hz
  simp only [inflate,path,sub_zero,one_mul,zero_mul,add_zero,id_eq]
  exact normal_one hz.1.1 hz.2

theorem inflate_end (z : V) : p.inflate 1 z = normal (p.f (fstSq z)) z := by simp [inflate,path]

theorem inflate_eq (t : ℝ) (hz : z ∈ aperture 0) (e : p.f (fstSq z) = fstSq z) :
    p.inflate t z = z := by
  rw [inflate,p.path_same t e,normal_one hz.1.1 hz.2]

theorem inflate_first (ht : t ∈ Times) (hz : z ∈ aperture 0) :
    fstSq (p.inflate t z) = p.path t (fstSq z) :=
  first_normal (hz.2.trans_le (p.path_bounds ht _).1) hz.2

theorem inflate_mem (top : p.f 1 = 1) (ht : t ∈ Times) (hz : z ∈ aperture 0) :
    p.inflate t z ∈ aperture 0 := by
  obtain ⟨_,a,b⟩ := block_iff.mp hz.1
  obtain ⟨l,r⟩ := p.path_bounds ht (fstSq z)
  refine ⟨block_iff.mpr ⟨normal_plane _ _,?_,?_⟩,?_⟩
  · rw [p.inflate_first ht hz]; exact r.trans ((p.mono.monotone a).trans_eq top)
  · rw [inflate,second_normal]; exact b
  · rw [p.inflate_first ht hz]; exact hz.2.trans_le l

theorem inflate_sharp (top : p.f 1 = 1) (ht : t ∈ Times) (hz : z ∈ sharp (p.f 0)) :
    p.inflate t z ∈ sharp (p.f 0) := by
  have h := sharp_sub p.positive hz
  refine ⟨(p.inflate_mem top ht h).1,?_⟩
  rw [p.inflate_first ht h]
  exact hz.2.trans (p.path_bounds ht _).1

theorem inflate_maps (top : p.f 1 = 1) :
    MapsTo (p.inflate 1) (aperture 0) (aperture (p.f 0)) := by
  intro z hz
  refine ⟨(p.inflate_mem top (right_mem_Icc.mpr zero_le_one) hz).1,?_⟩
  rw [inflate_end,first_normal (p.pos hz.2.le) hz.2]
  exact p.mono hz.2

theorem inflate_smooth :
    SmoothOn (fun x : ℝ × V => p.inflate x.1 x.2) (TrackSpace (aperture 0)) :=
  normal_sm (SmoothOn.of_contDiff (p.path_smooth.comp
    (contDiff_fst.prodMk (first_sm.comp contDiff_snd)))) (SmoothOn.of_contDiff contDiff_snd)
    (fun _ h => h.2.2.trans_le (p.path_bounds h.1 _).1) (fun _ h => h.2.2)

theorem deflate_maps : MapsTo p.deflate (aperture (p.f 0)) (aperture 0) := by
  intro z hz
  have h := p.positive.trans hz.2
  have a := p.back_pos hz.2
  obtain ⟨_,i,j⟩ := block_iff.mp hz.1
  refine ⟨block_iff.mpr ⟨normal_plane _ _,?_,?_⟩,?_⟩
  · rw [deflate,first_normal a h]
    exact (p.grows _).trans ((p.right hz.2.le).le.trans i)
  · rw [deflate,second_normal]; exact j
  · rw [deflate,first_normal a h]; exact a

theorem inflate_diff (top : p.f 1 = 1) :
    IsDiff (p.inflate 1) (aperture 0) (aperture (p.f 0)) := by
  have s : SmoothOn (p.inflate 1) (aperture 0) :=
    p.inflate_smooth.comp (SmoothOn.of_contDiff (contDiff_const.prodMk contDiff_id))
      (fun _ h => ⟨right_mem_Icc.mpr zero_le_one,h⟩)
  have b : SmoothOn p.deflate (aperture (p.f 0)) :=
    normal_sm (SmoothOn.of_contDiff (p.inverse.comp first_sm)) (SmoothOn.id _)
      (fun _ h => p.back_pos h.2) (fun _ h => p.positive.trans h.2)
  refine ⟨⟨p.inflate_maps top,s,p.deflate,?_,b.mono (p.inflate_maps top).image_subset⟩,?_⟩
  · intro x hx
    rw [p.inflate_end,deflate,first_normal (p.pos hx.2.le) hx.2,p.left]
    exact normal_cancel hx.1.1 (p.pos hx.2.le) hx.2
  · intro y hy
    refine ⟨_,p.deflate_maps hy,?_⟩
    rw [p.inflate_end,deflate,first_normal (p.back_pos hy.2) (p.positive.trans hy.2),
      p.right hy.2.le]
    exact normal_cancel hy.1.1 (p.back_pos hy.2) (p.positive.trans hy.2)

end Rise
end Brunnian.Relative.Tube
