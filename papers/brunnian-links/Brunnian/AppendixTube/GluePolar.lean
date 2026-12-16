module

public import Brunnian.AppendixTube.GlueDisk
public import Brunnian.EdgeCover.Rose

/-!
# Coordinates on a half-radius disk and its outer annulus

The annular part reads the given homotopy at time 2(1-r). At the
inner edge this is the normalized normal vector in one coordinate.
It agrees exactly with the linear filling of the half-radius disk.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Polar
open Set Function Topology Appendix Bouquet EdgeCover unitInterval

variable {n m : ℕ}

def values (m : ℕ) : C(Rose m,Fin m → ℂ) :=
  ⟨fun x i => (x.val.2 i).val,by fun_prop⟩

theorem values_ne (x : Rose m) (i : Fin m) : values m x i ≠ 0 :=
  Circle.coe_ne_zero _

def branch (i : Fin m) (w : ℂ) (j : Fin m) : ℂ := if j = i then w else 1

@[simp] theorem branch_self (i : Fin m) (w : ℂ) : branch i w i = w := ite_eq_left rfl

theorem branch_eq {i j : Fin m} {w : ℂ} (h : branch i w j ≠ 1) : j = i := by
  by_contra a
  exact h (ite_eq_right a)

def Sparse (p : Fin m → ℂ) : Prop := ∀ i j, p i ≠ 1 → p j ≠ 1 → i = j

theorem branch_sparse (i : Fin m) (w : ℂ) : Sparse (branch i w) :=
  fun _ _ a b => (branch_eq a).trans (branch_eq b).symm

@[simp] theorem values_loop (i : Fin m) (c : Circle) :
    values m (Wedge.loop () i c) = branch i c.val := by
  funext j
  change ((Wedge.loop () i c).val.2 j).val = _
  by_cases e : j = i
  · subst j
    rw [Wedge.loop_self,branch_self]
  · rw [Wedge.loop_other () e,branch,ite_eq_right e]
    rfl

theorem values_sparse (x : Rose m) : Sparse (values m x) := by
  rcases Wedge.cover () x with ⟨_,rfl⟩|⟨i,c,rfl⟩
  · exact fun _ _ a _ => (a rfl).elim
  rw [values_loop]
  exact branch_sparse _ _

def shell (n : ℕ) : Set (S n × Disk) := {p | 1/2 ≤ ‖p.2.val‖}

theorem shell_pos (p : shell n) : 0 < ‖p.val.2.val‖ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) p.property

def time (p : shell n) : I :=
  ⟨2 * (1 - ‖p.val.2.val‖), by
    have h : 1/2 ≤ ‖p.val.2.val‖ := p.property
    exact ⟨by linarith [disk_le p.val.2],by linarith⟩⟩

def angle (p : shell n) : Circle :=
  ⟨‖p.val.2.val‖⁻¹ • p.val.2.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (shell_pos p).ne'])⟩

theorem angle_continuous : Continuous (angle (n := n)) :=
  ((continuous_subtype_val.snd.subtype_val.norm.inv₀ fun p => (shell_pos p).ne').smul
    continuous_subtype_val.snd.subtype_val).subtype_mk _

def stage (n : ℕ) : C(shell n,I × S n × Circle) :=
  ⟨fun p => (time p,p.val.1,angle p), by
    have h : Continuous (time (n := n)) := by unfold time; fun_prop
    exact h.prodMk (continuous_subtype_val.fst.prodMk angle_continuous)⟩

theorem stage_half (p : shell n) (h : ‖p.val.2.val‖ = 1/2) :
    time p = 1 ∧ (angle p).val = 2 * p.val.2.val := by
  constructor
  · apply Subtype.ext
    change 2 * (1 - ‖p.val.2.val‖) = (1:ℝ)
    rw [h]
    norm_num
  · change ‖p.val.2.val‖⁻¹ • p.val.2.val = _
    rw [h,Complex.real_smul]
    norm_num

theorem stage_outer (u : S n) (c : Circle) (h : (u,onRim c) ∈ shell n) :
    stage n ⟨(u,onRim c),h⟩ = (0,u,c) := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl (Subtype.ext ?_))
  · change 2 * (1 - ‖c.val‖) = (0:ℝ)
    rw [Circle.norm_coe,sub_self,mul_zero]
  · change ‖c.val‖⁻¹ • c.val = _
    rw [Circle.norm_coe,inv_one,one_smul]

end Brunnian.AppendixTube.Polar
