import EmbeddedSurfaces.Surface.FillComplement

/-! Removing the widths of the circular planar holes on each vertical line. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace Column
def wall {g : ℕ} : Option (Fin g) → ℝ → ℝ
  | none => 0
  | some i => fun x => 1-(x-center i)^2

def floor (g : ℕ) (x : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun i : Option (Fin g) => wall i x)
theorem floor_le {g : ℕ} {x b : ℝ} : floor g x≤b ↔ 0≤b ∧ ∀ i : Fin g, 1-(x-center i)^2≤b := by
  simp [floor,Option.forall,wall]
theorem floor_lt {g : ℕ} {x b : ℝ} : floor g x<b ↔ 0<b ∧ ∀ i : Fin g, 1-(x-center i)^2<b := by
  simp [floor,Option.forall,wall]
theorem floor_nonneg (g : ℕ) (x : ℝ) : 0≤floor g x := (floor_le.mp le_rfl).1
theorem floor_one (g : ℕ) (x : ℝ) : floor g x≤1 :=
  floor_le.mpr ⟨zero_le_one,fun i => by linarith [sq_nonneg (x-center i)]⟩
theorem floor_cont (g : ℕ) : Continuous (floor g) := by
  apply Continuous.finset_sup'_apply
  rintro (_|i) _ <;> unfold wall <;> fun_prop

theorem left {g : ℕ} {x : ℝ} (h : x<2) (i : Fin g) : 1-(x-center i)^2<0 := by
  have lo : 3≤center i := by
    unfold center
    have hi : 0≤(i.val:ℝ) := by positivity
    linarith
  nlinarith [mul_pos (show 0<center i-x-1 by linarith) (show 0<center i-x+1 by linarith)]

theorem floor_left {g : ℕ} {x : ℝ} (h : x<2) : floor g x=0 :=
  le_antisymm (floor_le.mpr ⟨le_rfl,fun i => (left h i).le⟩) (floor_nonneg ..)

def ceiling (g : ℕ) (x : ℝ) := (radius g)^2-x^2
private theorem big {g : ℕ} {x : ℝ} (h : 0<floor g x) : 2≤ceiling g x := by
  have k : ¬floor g x≤0 := not_le.mpr h
  rw [floor_le] at k; push_neg at k
  obtain ⟨i,hi⟩:= k le_rfl
  have a : |x-center i|<1 := by rw [←abs_one,←sq_lt_sq]; linarith
  obtain ⟨l,u⟩:=abs_lt.mp a
  have c : 3≤center i := by
    unfold center
    have hi : 0≤(i.val:ℝ) := by positivity
    linarith
  have margin:=center_margin i
  have r:=radius_pos g
  unfold ceiling
  nlinarith [mul_nonneg (show 0≤radius g-x-2 by linarith) (show 0≤radius g+x by linarith)]

def scale (g : ℕ) (x : ℝ) := Real.sqrt (1-floor g x/max 2 (ceiling g x))
theorem scale_cont (g : ℕ) : Continuous (scale g) := by
  unfold scale
  apply Real.continuous_sqrt.comp
  exact continuous_const.sub ((floor_cont g).div (show Continuous (fun x => max 2 (ceiling g x)) by unfold ceiling; fun_prop)
    (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _))))
theorem scale_sq (g : ℕ) (x : ℝ) : (scale g x)^2=1-floor g x/max 2 (ceiling g x) := by
  unfold scale; apply Real.sq_sqrt
  have v : 0<max 2 (ceiling g x) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  apply sub_nonneg.mpr
  rw [div_le_one v]
  linarith [floor_one g x,le_max_left 2 (ceiling g x)]
theorem scale_pos (g : ℕ) (x : ℝ) : 0<scale g x := by
  apply Real.sqrt_pos.mpr; apply sub_pos.mpr
  rw [div_lt_one (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _))]
  linarith [floor_one g x,le_max_left 2 (ceiling g x)]
theorem area (g : ℕ) (x : ℝ) : ceiling g x*(scale g x)^2=ceiling g x-floor g x := by
  rw [scale_sq]
  rcases eq_or_lt_of_le (floor_nonneg g x) with z|h
  · simp [←z]
  · rw [max_eq_right (big h)]; field_simp [(lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (big h)).ne'] <;> ring

def signed (y v : ℝ) := if y≤0 then -Real.sqrt v else Real.sqrt v
theorem signed_sq {y v : ℝ} (v₀ : 0≤v) : (signed y v)^2=v := by
  unfold signed; split <;> simp [Real.sq_sqrt v₀]

theorem signed_cont {X : Type*} [TopologicalSpace X] {y v : X→ℝ}
    (a : Continuous y) (b : Continuous v) (h : ∀ p, y p=0 → v p=0) :
    Continuous (fun p => signed (y p) (v p)) := by
  exact Continuous.if_le (Real.continuous_sqrt.comp b).neg (Real.continuous_sqrt.comp b) a continuous_const
    (fun p e => by simp [h p e])

theorem signed_inverse {y a t : ℝ} (ha : a≤y^2) (ht : 0<t) (clean : y≠0 → a<y^2) :
    signed (signed y (y^2-a)/t) ((signed y (y^2-a)/t*t)^2+a)=y := by
  rw [div_mul_cancel₀ _ ht.ne',signed_sq (sub_nonneg.mpr ha),sub_add_cancel]
  unfold signed
  try rw [Real.sqrt_sq_eq_abs]
  by_cases hy : y≤0
  · rw [ite_eq_left hy,ite_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) ht.le),abs_of_nonpos hy,neg_neg]
  · rw [ite_eq_right hy,ite_eq_right (not_le.mpr (div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (clean (by linarith)))) ht)),abs_of_pos (lt_of_not_ge hy)]

theorem signed_forward {y a t : ℝ} (ha : 0≤a) (ht : 0<t) :
    signed (signed y ((y*t)^2+a)) ((signed y ((y*t)^2+a))^2-a)/t=y := by
  rw [signed_sq (add_nonneg (sq_nonneg _) ha),add_sub_cancel_right]
  unfold signed
  by_cases hy : y≤0
  · rw [ite_eq_left hy,ite_eq_left (neg_nonpos.mpr (Real.sqrt_nonneg _)),
      Real.sqrt_sq_eq_abs,abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy ht.le),neg_neg,mul_div_cancel_right₀ _ ht.ne']
  · have pos : 0< (y*t)^2+a := by nlinarith [sq_pos_of_pos (mul_pos (lt_of_not_ge hy) ht)]
    rw [ite_eq_right hy,ite_eq_right (not_le.mpr (Real.sqrt_pos.mpr pos)),Real.sqrt_sq_eq_abs,
      abs_of_pos (mul_pos (lt_of_not_ge hy) ht),mul_div_cancel_right₀ _ ht.ne']

end Column
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Column.area
