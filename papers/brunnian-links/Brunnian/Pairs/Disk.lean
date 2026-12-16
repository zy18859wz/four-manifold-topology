module

public import Brunnian.Pairs.Chart
public import Brunnian.Partner.Packing
public import Brunnian.Units.Stereo

/-!
# A simultaneous chart for a cutting disk

Swap the normal and tangential coordinates before using a fractional
half-space chart. The tangential coordinates now include the coordinate
normal to the boundary. Both old normal coordinates stay zero on the
marked half-plane.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner HalfCharts

variable {x : V}

abbrev rotate := Packing.swap 2 2

theorem rotate_radius (z : V) : squareSum 0 4 (rotate z) = squareSum 0 4 z := by
  rw [KnotUnits.Stereo.sq4,KnotUnits.Stereo.sq4]
  change z 2^2 + z 3^2 + z 0^2 + z 1^2 = _
  ring

theorem rotate_involutive (hz : x ∈ plane 4) : rotate (rotate x) = x := by
  unfold rotate
  rw [Packing.swap,Packing.swap,Packing.snd_pair (Packing.fst_plane _ _) (by decide : 2+2 ≤ 10),
    Packing.fst_pair (Packing.snd_plane (m := 2) (n := 2) hz),Packing.unpack]

theorem rotate_disk : IsDiff rotate (disk 4) (disk 4) := by
  have d := Packing.swap_diff (m := 2) (n := 2) (by decide)
    (show plane 2 ⊆ plane 2 from Subset.rfl) (show plane 2 ⊆ plane 2 from Subset.rfl)
  rw [Packing.prod_planes] at d
  have h : MapsTo rotate (disk 4) (disk 4) :=
    fun _ hx => ⟨d.maps hx.1,by rw [rotate_radius]; exact hx.2⟩
  exact ⟨d.toIsEmb.restrict (fun _ h => h.1) h,
    fun _ h' => ⟨_,h h',rotate_involutive h'.1⟩⟩

theorem disk_chart (hx : x ∈ sphere 3) (h₀ : x 0 = 0) (h₁ : x 1 = 0) :
    ∃ (u : V) (k : V → V), u ∈ plane 2 ∧ u 0 = 0 ∧ k u = x ∧
      NearDiff k (half 4) (disk 4) u ∧
      ∀ z ∈ plane 2, k z 0 = 0 ∧ k z 1 = 0 := by
  have hz : rotate x ∈ disk 4 := rotate_disk.maps ⟨hx.1,hx.2.le⟩
  have p : squareSum 0 4 (rotate x) = 1 := (rotate_radius x).trans hx.2
  obtain ⟨a,ha,h⟩ : ∃ a : ℝ, a^2 = 1 ∧ 0 < den 4 a (rotate x) := by
    by_cases h : 0 ≤ rotate x 0
    · exact ⟨1,by norm_num,by unfold den; linarith⟩
    · exact ⟨-1,by norm_num,by unfold den; linarith⟩
  let u := fractional 4 a 1 (rotate x)
  let k := rotate ∘ fractional 4 1 a
  have e := chart (n := 4) (by decide) ha
  have i : NearDiff (fractional 4 a 1) (disk 4) (half 4) (rotate x) := by
    refine ⟨_,univ,open_patch _ _,isOpen_univ,⟨hz,h⟩,?_⟩
    rw [inter_univ]
    exact e
  have f := i.comp (NearDiff.of_diff rotate_disk ⟨hx.1,hx.2.le⟩)
  have b : (1 : ℝ)^2 = 1 := by norm_num
  have inv (y) (hy : y ∈ disk 4) (w : rotate y ∈ patch 4 a) :
      k (fractional 4 a 1 (rotate y)) = y := by
    rw [show k _ = rotate (fractional 4 1 a (fractional 4 a 1 (rotate y))) from rfl,
      undo (by decide) ha b w,rotate_involutive hy.1]
  refine ⟨u,k,?_,?_,inv x ⟨hx.1,hx.2.le⟩ h,(inverse_near f ?_).1,?_⟩
  · intro j hj
    by_cases hj' : 4 ≤ j.val
    · exact (on_plane (by decide) hz.1) j hj'
    have n : rotate x j = 0 := by
      rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
      · exact h₀
      exact h₁
    simp [u,fractional,show j ≠ 0 by omega,n]
  · change 1 * (1 - squareSum 0 4 (rotate x)) / den 4 a (rotate x) = 0
    rw [p,sub_self,mul_zero,zero_div]
  · have q := (NearDiff.of_diff rotate_disk ⟨hx.1,hx.2.le⟩).tendsto
    filter_upwards [self_mem_nhdsWithin,q (mem_nhdsWithin_of_mem_nhds
      ((open_patch 4 a).mem_nhds h))] with y hy k' using inv y hy k'
  · intro z hz'
    change 2 * z 2 / den 4 1 z = 0 ∧ 2 * z 3 / den 4 1 z = 0
    simp [hz' 2 (by decide),hz' 3 (by decide)]

end Brunnian.Pairs
