module

public import Brunnian.DiskProduct.Coordinates

/-!
# Drilling the product block

Translation and rescaling in just the first complex coordinate give genuine
smooth tubes before rounding. They avoid the block corner. Their relative
open normal disks have complement precisely the embedded product R × D².
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct.Holes
open Relative KnotUnits Stereo Set Function

variable {ι : Type} (H : Holes ι)

def affine (i : ι) (p : V) := pair (H.q i + H.r i • fst p) (snd p)
def back (i : ι) (p : V) := pair ((H.r i)⁻¹ • (fst p - H.q i)) (snd p)

theorem affine_cancel (i : ι) : LeftInvOn (H.back i) (H.affine i) block := by
  intro p hp
  unfold affine back
  rw [fst_pair,snd_pair,add_sub_cancel_left,inv_smul_smul₀ (H.pos i).ne',unpack hp.1]

theorem back_cancel (i : ι) : LeftInvOn (H.affine i) (H.back i) block := by
  intro p hp
  unfold affine back
  rw [fst_pair,snd_pair,smul_inv_smul₀ (H.pos i).ne',add_sub_cancel,unpack hp.1]

theorem distance (i : ι) (p : V) : dist (fst (H.affine i p)) (H.q i) = H.r i * ‖fst p‖ := by
  unfold affine
  rw [dist_eq_norm,fst_pair,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (H.pos i).le]

theorem radius (i : ι) {p : V} (hp : p ∈ block) :
    fst (H.affine i p) ∈ Metric.closedBall (H.q i) (H.r i) := by
  rw [Metric.mem_closedBall,H.distance]
  exact mul_le_of_le_one_right (H.pos i).le (block_iff.mp hp).2.1

theorem strictly_inside (i : ι) {p : V} (hp : p ∈ block) : ‖fst (H.affine i p)‖ < 1 :=
  H.small_ball i (H.radius i hp)

theorem affine_maps (i : ι) : MapsTo (H.affine i) block (block \ corner) := by
  intro p hp
  refine ⟨block_iff.mpr ⟨pt_plane4 _ _ _ _,(H.strictly_inside i hp).le,
    (block_iff.mp hp).2.2⟩,fun he => (H.strictly_inside i hp).ne ?_⟩
  have e := he.2.1
  rwa [fst_eq,unit_square] at e

theorem smooth_affine (i : ι) : IsEmb (H.affine i) block (block \ corner) := by
  refine ⟨H.affine_maps i,?_,H.back i,H.affine_cancel i,?_⟩
  · unfold affine pair fst snd
    simp only [Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    apply SmoothOn.point <;> exact .of_contDiff (by fun_prop)
  · unfold back pair fst snd
    simp only [Complex.sub_re,Complex.sub_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    apply SmoothOn.point <;> exact .of_contDiff (by fun_prop)

theorem back_mem (i : ι) {p : V} (hp : p ∈ block) (hi : dist (fst p) (H.q i) ≤ H.r i) :
    H.back i p ∈ block := by
  refine block_iff.mpr ⟨pt_plane4 _ _ _ _,?_,(block_iff.mp hp).2.2⟩
  unfold back
  rw [fst_pair,norm_smul,← dist_eq_norm,Real.norm_of_nonneg (inv_nonneg.mpr (H.pos i).le),
    inv_mul_le_iff₀ (H.pos i),mul_one]
  exact hi

theorem omits (i : ι) {p : V} (hp : p ∈ block) :
    p ∈ H.affine i '' normalOpen ↔ dist (fst p) (H.q i) < H.r i := by
  constructor
  · rintro ⟨x,⟨hx,hl⟩,rfl⟩
    rw [fst_eq] at hl
    rw [H.distance]
    exact mul_lt_of_lt_one_right (H.pos i) (by nlinarith [norm_nonneg (fst x)])
  · intro hi
    refine ⟨_,⟨H.back_mem i hp hi.le,?_⟩,H.back_cancel i hp⟩
    have e : ‖fst (H.back i p)‖ < 1 := by
      rw [back,fst_pair,norm_smul,← dist_eq_norm,Real.norm_of_nonneg (inv_nonneg.mpr (H.pos i).le),
        inv_mul_lt_iff₀ (H.pos i),mul_one]
      exact hi
    rw [fst_eq]
    nlinarith [norm_nonneg (fst (H.back i p))]

theorem core_image (i : ι) : H.affine i '' core = Fibers.fiber (coord (H.q i)) := by
  ext p
  constructor
  · rintro ⟨x,⟨hx,h0,h1⟩,rfl⟩
    have e : fst x = 0 := Complex.ext h0 h1
    refine ⟨(H.affine_maps i hx).1,congrArg coord ?_⟩
    change fst (H.affine i x) = _
    rw [affine,fst_pair,e,smul_zero,add_zero]
  · rintro ⟨hp,he⟩
    have e : fst p = H.q i := coord_injective he
    have b : fst (H.back i p) = 0 := by rw [back,fst_pair,e,sub_self,smul_zero]
    exact ⟨_,⟨H.back_mem i hp (by rw [e,dist_self]; exact (H.pos i).le),
      congrArg Complex.re b,congrArg Complex.im b⟩,H.back_cancel i hp⟩

theorem range_pack : range H.pack = block \ ⋃ i, H.affine i '' normalOpen := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨H.pack_mem a,fun h => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ((H.mem_R.mp a.1.property).2 i).not_gt ((H.omits i (H.pack_mem a)).mp hi)
  · rintro ⟨hp,hn⟩
    obtain ⟨h,b,c⟩ := block_iff.mp hp
    have hR : fst p ∈ H.R := H.mem_R.mpr ⟨b,fun i => le_of_not_gt fun e =>
      hn (mem_iUnion.mpr ⟨i,(H.omits i hp).mpr e⟩)⟩
    exact ⟨(⟨_,hR⟩,⟨snd p,Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩),unpack h⟩

end Brunnian.DiskProduct.Holes
