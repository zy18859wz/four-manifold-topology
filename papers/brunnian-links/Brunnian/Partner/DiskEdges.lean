module

public import Brunnian.Partner.Openness
public import Brunnian.Relative.Compact

/-! # The boundary and interior of the closed Euclidean disk -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Topology

variable {n : ℕ} {U : Region} {x : V}

theorem squareSum_smul (a b : ℕ) (t : ℝ) (x : V) :
    squareSum a b (t • x) = t ^ 2 * squareSum a b x := by
  unfold squareSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_pow]

theorem plane_smul (hx : x ∈ plane n) (t : ℝ) : t • x ∈ plane n := by
  intro i hi
  simp [hx i hi]

theorem inside_disk_iff :
    x ∈ inside n (disk n) ↔ x ∈ plane n ∧ squareSum 0 n x < 1 := by
  constructor
  · intro hx
    refine ⟨hx.1.1,hx.1.2.lt_of_ne ?_⟩
    intro he
    obtain ⟨W,hw,hxW,sub⟩ := Partner.plane_local
      (show disk n ⊆ plane n from fun _ h => h.1) hx
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    have ho : (fun t : ℝ => t • x) ⁻¹' W ∈ 𝓝 1 :=
      hc.continuousAt.preimage_mem_nhds (hw.mem_nhds (by simpa))
    obtain ⟨a,b,h,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
    obtain ⟨t,ht,htb⟩ := exists_between h.2
    have hd := (sub ⟨plane_smul hx.1.1 t,hi ⟨h.1.trans ht,htb⟩⟩).2
    rw [squareSum_smul,he] at hd
    nlinarith
  · rintro ⟨hx,h⟩
    let U := {y : V | squareSum 0 n y < 1}
    have hu : IsOpen U := isOpen_lt (Relative.continuous_sum 0 n) continuous_const
    have e : disk n ∩ U = plane n ∩ U := by
      exact Set.ext fun _ => ⟨fun hy => ⟨hy.1.1,hy.2⟩,
        fun hy => ⟨⟨hy.1,le_of_lt hy.2⟩,hy.2⟩⟩
    exact ⟨⟨hx,h.le⟩,U,U,hu,hu,h,by rw [e]⟩

theorem edge_disk (n : ℕ) : edge (n+1) (disk (n+1)) = sphere n := by
  ext x
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx.1,le_antisymm hx.2 (le_of_not_gt fun lt => h (inside_disk_iff.mpr ⟨hx.1,lt⟩))⟩
  · intro hx
    exact ⟨⟨hx.1,hx.2.le⟩,fun h => (inside_disk_iff.mp h).2.ne hx.2⟩

end Brunnian

