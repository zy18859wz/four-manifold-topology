module

public import Brunnian.Geometry.Alexander
public import Brunnian.Basis.Morse
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Small coordinate balls

These lemmas supply a simply connected smooth chart inside any prescribed
open set meeting the intrinsic interior, without a new positioning input.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

theorem disk4_contractible : ContractibleSpace ↥(disk 4) := by
  rw [contractible_iff_id_nullhomotopic]
  have hz : (0 : V) ∈ disk 4 := ⟨fun _ _ => rfl,by simp [squareSum]⟩
  have a (t : unitInterval) : 1-t.val ∈ Times :=
    ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
  refine ⟨⟨0,hz⟩,⟨⟨⟨fun z => ⟨_,Alexander.scale_ball (a z.1) z.2.property⟩,?_⟩,?_,?_⟩⟩⟩
  · apply Continuous.subtype_mk
    fun_prop
  · intro x
    apply Subtype.ext
    change ((1:ℝ) - 0) • x.val = x.val
    simp
  · intro x
    apply Subtype.ext
    change ((1:ℝ) - 1) • x.val = 0
    simp

theorem disk4_body (m : ManifoldDim 4 (disk 4)) :
    ∃ A : Four, A.pts = disk 4 ∧ Subsingleton A.π := by
  let _ := disk4_contractible
  let x : ↥(disk 4) := ⟨0,fun _ _ => rfl,by simp [squareSum]⟩
  exact ⟨⟨disk 4,x,m⟩,rfl,inferInstanceAs (Subsingleton (FundamentalGroup ↥(disk 4) x))⟩

theorem small_flat_ball {W : Region} (hW : IsOpen W) {x : V} (hx : x ∈ plane 4 ∩ W) :
    ∃ a, IsEmb a (disk 4) (plane 4 ∩ W) := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hW x hx.2
  let t := r / 2
  have ht : 0 < t := half_pos hr
  let a := fun y : V => x + t • y
  let b := fun y : V => t⁻¹ • (y - x)
  refine ⟨a,?_,SmoothOn.of_contDiff (by unfold a; fun_prop),b,?_,
    SmoothOn.of_contDiff (by unfold b; fun_prop)⟩
  · intro y hy
    refine ⟨fun j hj => ?_,hb ?_⟩
    · simp [a,hx.1 j hj,hy.1 j hj]
    · rw [Metric.mem_ball,dist_eq_norm]
      unfold a
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le (Alexander.bounded hy))
        (half_lt_self hr)
  · intro y _
    unfold b a
    rw [add_sub_cancel_left,inv_smul_smul₀ ht.ne']

theorem small_ball {X W : Region} (hW : IsOpen W) (h : (W ∩ int4 X).Nonempty) :
    ∃ a, IsEmb a (disk 4) (W ∩ X) := by
  obtain ⟨x,hx,hs,U,O,hU,hO,hxU,f,hf⟩ := h
  obtain ⟨P,hP,hd⟩ := Morse.restrict_source hf hW
  have h₀ := hd.maps ⟨⟨hs,hxU⟩,hx⟩
  have he : IsDiff f ((X ∩ U) ∩ W) (plane 4 ∩ (O ∩ P)) := by
    rw [← inter_assoc]
    exact hd
  obtain ⟨a,ha⟩ := small_flat_ball (hO.inter hP) (x := f x) ⟨h₀.1.1,h₀.1.2,h₀.2⟩
  obtain ⟨g,hg,_,_⟩ := he.inverse_exists
  have b := hg.toIsEmb.comp ha
  exact ⟨_,b.restrict Subset.rfl fun _ hz => ⟨(b.maps hz).2,(b.maps hz).1.1⟩⟩

end Brunnian
