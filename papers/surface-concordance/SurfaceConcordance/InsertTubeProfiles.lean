import SurfaceConcordance.InsertAnnulus

/-! The first homotopy pinches the waist to the start of the arc.
The second moves the collapsed sphere's pole along the very same arc. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric Concat
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c)
namespace Tube

def radius (t : I) : ℝ := 1 - (unlow t : ℝ) + (unhigh t : ℝ)
def blend (r s t : I) := Icc.convexComb s t r

theorem high_zero (t : I) : unhigh (low t) = 0 := by
  unfold unhigh
  apply Set.projIcc_of_le_left
  change 2 * ((t:ℝ)/2) - 1 ≤ 0
  linarith [t.property.2]

theorem low_one (t : I) : unlow (high t) = 1 := by
  unfold unlow
  apply Set.projIcc_of_right_le
  change 1 ≤ 2 * (((t:ℝ)+1)/2)
  linarith [t.property.1]

@[simp] theorem radius_low (t : I) : radius (low t) = 1 - (t:ℝ) := by
  simp [radius,high_zero]

@[simp] theorem radius_high (t : I) : radius (high t) = (t:ℝ) := by
  simp [radius,low_one]

theorem continuous_blend {Z : Type*} [TopologicalSpace Z] {r s t : Z → I}
    (a : Continuous r) (b : Continuous s) (c : Continuous t) :
    Continuous fun z => blend (r z) (s z) (t z) := by
  apply Continuous.subtype_mk
  change Continuous fun z => (1 - (r z:ℝ)) * (s z:ℝ) + (r z:ℝ) * (t z:ℝ)
  fun_prop

variable (D : C(I × Euc 3,X))
def shrink : C(I × I × Direction,X) where
  toFun z := D (blend z.1 z.2.1 (unhigh z.2.1),
    (1 - (z.1:ℝ) + (z.1:ℝ) * radius z.2.1) • z.2.2.val)
  continuous_toFun := by
    apply D.continuous.comp
    apply Continuous.prodMk
    · exact continuous_blend continuous_fst continuous_snd.fst (unhigh_cont.comp continuous_snd.fst)
    · have h₁ := unhigh_cont
      have h₂ := unlow_cont
      unfold radius
      fun_prop

def slide : C(I × I × Direction,X) where
  toFun z := D (blend z.1 (unhigh z.2.1) (unlow z.2.1),radius z.2.1 • z.2.2.val)
  continuous_toFun := by
    apply D.continuous.comp
    apply Continuous.prodMk
    · exact continuous_blend continuous_fst (unhigh_cont.comp continuous_snd.fst)
        (unlow_cont.comp continuous_snd.fst)
    · have h₁ := unhigh_cont
      have h₂ := unlow_cont
      unfold radius
      fun_prop

theorem profiles (r : I) (z : I × Direction) (endpt : z.1 = 0 ∨ z.1 = 1) :
    shrink D (r,z) = D (z.1,z.2.val) ∧ slide D (r,z) = D (z.1,z.2.val) := by
  have l : low 0 = 0 := by apply Subtype.ext; change (0:ℝ)/2=0; norm_num
  have h : high 1 = 1 := by apply Subtype.ext; change ((1:ℝ)+1)/2=1; norm_num
  have hh : unhigh z.1 = z.1 := by
    rcases endpt with e|e
    · rw [e]; simpa only [l] using high_zero 0
    · rw [e]; simpa only [h] using unhigh_high 1
  have hl : unlow z.1 = z.1 := by
    rcases endpt with e|e
    · rw [e]; simpa only [l] using unlow_low 0
    · rw [e]; simpa only [h] using low_one 1
  have hr : radius z.1 = 1 := by unfold radius; rw [hh,hl]; ring
  simp [shrink,slide,blend,hh,hl,hr]

theorem shrink_start (z : I × Direction) : shrink D (0,z) = D (z.1,z.2.val) := by
  simp [shrink,blend]

theorem meet (z : I × Direction) : shrink D (1,z) = slide D (0,z) := by
  simp [shrink,slide,blend]

theorem slide_low (t : I) (u : Direction) :
    slide D (0,low t,u) = D (0,(1-(t:ℝ)) • u.val) := by
  simp [slide,blend,high_zero]

theorem slide_high (t : I) (u : Direction) :
    slide D (1,high t,u) = D (1,(t:ℝ) • u.val) := by
  simp [slide,blend,low_one]

theorem slide_seam (r : I) (u : Direction) : slide D (r,high 0,u) = D (r,0) := by
  have e : blend r 0 1 = r := by
    apply Subtype.ext
    change (1 - (r:ℝ))*0 + (r:ℝ)*1 = r
    ring
  simp [slide,low_one,e]

end Tube
end SurfaceConcordance.Sphere
