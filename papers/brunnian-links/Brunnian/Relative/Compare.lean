module

public import Brunnian.Relative.Faces
public import Brunnian.Relative.Compact

/-! # Relative isotopy from half-ball coordinates agreeing near the flat faces -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function

theorem compact_halfBall : IsCompact halfBall :=
  (compact_disk 3).inter_right (isClosed_le continuous_const (continuous_apply _))

theorem uniform_height {ι : Type} [Finite ι] {U : ι → Region}
    (ho : ∀ i, IsOpen (U i)) (hf : ∀ i, flat ⊆ U i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ i x, x ∈ halfBall → x 2 ≤ 3*ε → x ∈ U i := by
  let bad := ⋃ i, halfBall \ U i
  have hc : IsCompact bad := isCompact_iUnion fun i => compact_halfBall.diff (ho i)
  rcases bad.eq_empty_or_nonempty with he | hn
  · refine ⟨1/2, by norm_num, by norm_num, ?_⟩
    intro i x hx _
    by_contra h
    have hx' : x ∈ bad := mem_iUnion.mpr ⟨i, hx, h⟩
    rw [he] at hx'
    exact hx'
  obtain ⟨y, hy, low⟩ := hc.exists_isMinOn hn (continuous_apply (2 : Fin 10)).continuousOn
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  have hp : 0 < y 2 := lt_of_le_of_ne hi.1.2 fun h => hi.2 (hf i ⟨hi.1, h.symm⟩)
  refine ⟨y 2 / 4, by positivity, by linarith [height_le hi.1], ?_⟩
  intro j x hx hl
  by_contra h
  have h' : y 2 ≤ x 2 := low (show x ∈ bad from mem_iUnion.mpr ⟨j, hx, h⟩)
  linarith

namespace HalfBalls

variable {ι : Type} [Finite ι] {X : Four}

theorem compare (ext : FaceExtension) (B C : HalfBalls ι X)
    (h : ∀ i, ∃ U : Region, IsOpen U ∧ flat ⊆ U ∧ EqOn (B.b i) (C.b i) (halfBall ∩ U)) :
    Isotopic true X.pts (bd4 X.pts) B.disks C.disks := by
  choose U ho hf he using h
  obtain ⟨ε, hε, hs, small⟩ := uniform_height ho hf
  have hB := B.slide_isotopy ext hε hs
  have hC := C.slide_isotopy ext hε hs
  have eq : (fun i => B.b i '' (heightMap (slide ε 1) '' curved)) =
      (fun i => C.b i '' (heightMap (slide ε 1) '' curved)) := by
    funext i
    apply image_congr
    rintro _ ⟨x, hx, rfl⟩
    have hm := height_maps hε hs (right_mem_Icc.mpr zero_le_one) (curved_subset hx)
    have ht : x 2 ∈ Times := ⟨hx.2, height_le (curved_subset hx)⟩
    exact he i ⟨hm, small i _ hm (slide_end hε ht)⟩
  rw [eq] at hB
  have sub (D : HalfBalls ι X) (i : ι) : D.disks i ⊆ X.pts :=
    (image_mono curved_subset).trans (D.emb i).maps.image_subset
  exact hB.trans (hC.symm edge_subset (sub C)) (sub B)

end HalfBalls
end Brunnian.Relative

