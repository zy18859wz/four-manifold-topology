module

public import Brunnian.Partner.LocalInverse

/-! # Extending half-space embeddings in the same dimension -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Topology
open scoped ContDiff

variable {U : Region} {f : V → V} {x : V} {n : ℕ}

theorem unique_half (hn : 1 ≤ n) (hu : IsOpen U) :
    UniqueDiffOn ℝ (selectPlane n ⁻¹' (half n ∩ U)) := by
  let H := {y : V | 0 ≤ y 0}
  have hc : Convex ℝ H := by
    intro y hy z hz a b ha hb _
    exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
  have hp : (interior H).Nonempty := by
    have h : IsOpen {y : V | 0 < y 0} := isOpen_lt continuous_const (continuous_apply _)
    have sub : {y : V | 0 < y 0} ⊆ H := by
      intro y hy
      change (0 : ℝ) < y 0 at hy
      exact hy.le
    exact ⟨fun _ => 1,interior_maximal sub h (show (0:ℝ) < 1 from one_pos)⟩
  have e : selectPlane n ⁻¹' (half n ∩ U) = H ∩ selectPlane n ⁻¹' U := by
    ext y
    have z : selectPlane n y 0 = y 0 := by simp [selectPlane,show 0 < n by omega]
    exact ⟨fun h => ⟨show 0 ≤ y 0 by rw [← z]; exact h.1.2,h.2⟩,
      fun h => ⟨⟨selectPlane_mem _ _,show 0 ≤ selectPlane n y 0 by rw [z]; exact h.1⟩,h.2⟩⟩
  rw [e]
  exact fun y hy => (uniqueDiffOn_convex hc hp y hy.1).inter
    ((hu.preimage (selectPlane_smooth n).continuous).mem_nhds hy.2)

def extend (n : ℕ) (p : V → V) := padded n (selectPlane n ∘ p)

theorem extend_plane (n : ℕ) (p : V → V) (x : V) : extend n p x ∈ plane n ↔ x ∈ plane n := by
  have e (i : Fin 10) (hi : n ≤ i.val) : extend n p x i = x i := by
    simp [extend,padded,selectPlane,not_lt.mpr hi]
  exact ⟨fun h i hi => (e i hi).symm.trans (h i hi),
    fun h i hi => (e i hi).trans (h i hi)⟩

theorem extend_smooth {p : V → V} (h : ContDiffOn ℝ ∞ p U) (n : ℕ) :
    ContDiffOn ℝ ∞ (extend n p) (selectPlane n ⁻¹' U) := by
  have hs := selectPlane_smooth n
  have hd := hs.comp_contDiffOn h
  exact (hd.comp hs.contDiffOn (fun _ hy => hy)).add (contDiff_id.sub hs).contDiffOn

/-- An embedded relative open half-space chart extends across its edge
as a diffeomorphism between relative open sets of the full plane. -/
theorem extend_half (hn : 1 ≤ n) (hu : IsOpen U) (hx : x ∈ half n ∩ U)
    (hf : IsEmb f (half n ∩ U) (plane n)) :
    ∃ (p : V → V) (W Z : Region), IsOpen W ∧ IsOpen Z ∧ x ∈ W ∧ W ⊆ U ∧
      IsDiff p (plane n ∩ W) (plane n ∩ Z) ∧ EqOn p f (half n ∩ W) := by
  obtain ⟨O,ho,hxO,g,hg,e⟩ := hf.smooth x hx
  have m : x ∈ selectPlane n ⁻¹' (half n ∩ U) := by
    rw [mem_preimage,selectPlane_eq hx.1.1]
    exact hx
  let T := U ∩ selectPlane n ⁻¹' O
  have ht : IsOpen T := hu.inter (ho.preimage (selectPlane_smooth n).continuous)
  have hxt : x ∈ T := ⟨hx.2,by rw [mem_preimage,selectPlane_eq hx.1.1]; exact hxO⟩
  have hs : ContDiffOn ℝ ∞ (extend n g) T := (extend_smooth hg n).mono inter_subset_right
  have ee (y) (hy : y ∈ selectPlane n ⁻¹' (half n ∩ U)) (hyt : y ∈ T) :
      padded n f y = extend n g y := by
    rw [extend,padded,padded,comp_apply,← e ⟨hy,hyt.2⟩,selectPlane_eq (hf.maps hy)]
  have hi := unit_derivative (padded_emb hf) m (unique_half hn hu x m)
    (hs.contDiffAt (ht.mem_nhds hxt)) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)]
        with y hy hyt using ee y hy hyt)
  obtain ⟨W,hw,hxW,ws,hz,hd⟩ := ambient_inverse ht hxt hs hi
  refine ⟨_,W,_,hw,hz,hxW,ws.trans inter_subset_left,
    hd.toIsEmb.on_image inter_subset_right ?_,?_⟩
  · ext z
    exact ⟨fun ⟨y,hy,ey⟩ => ⟨ey ▸ (extend_plane _ _ _).mpr hy.1,⟨y,hy.2,ey⟩⟩,
      fun ⟨hz,y,hy,ey⟩ => ⟨y,⟨(extend_plane _ _ _).mp (ey.symm ▸ hz),hy⟩,ey⟩⟩
  · intro y hy
    have hm : y ∈ selectPlane n ⁻¹' (half n ∩ U) := by
      rw [mem_preimage,selectPlane_eq hy.1.1]
      exact ⟨hy.1,(ws hy.2).1⟩
    rw [← ee y hm (ws hy.2),padded,selectPlane_eq hy.1.1,sub_self,add_zero]

end Brunnian.Partner
