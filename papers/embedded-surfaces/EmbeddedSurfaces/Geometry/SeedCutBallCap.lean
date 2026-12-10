import EmbeddedSurfaces.Geometry.SeedCutBallFloor

/-! Flatten the outer roof to height two on a neighborhood of every hole,
while fixing the entire horizontal band containing the unit holes. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

def outerHeight (g : ℕ) (x : ℝ) := Real.sqrt ((radius g)^2-x^2)
def capHeight (g : ℕ) (x : ℝ) := min 2 (outerHeight g x)

private def clip (y : ℝ) := max (-1) (min 1 y)
private def scale (T : ℝ) := max 1 (T-1)
private theorem scale_pos (T : ℝ) : 0 < scale T := zero_lt_one.trans_le (le_max_left ..)
private def move (q y : ℝ) := clip y + q*(y-clip y)

private theorem clip_eq {y : ℝ} (h : |y|≤1) : clip y = y :=
  by simp [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

private theorem clip_move {q : ℝ} (h : 0<q) (y : ℝ) : clip (move q y) = clip y := by
  by_cases l : y < -1
  · have c : clip y = -1 := by simp [clip,min_eq_right (show y≤1 by linarith),max_eq_left l.le]
    have k : move q y ≤ -1 := by rw [move,c]; linarith [mul_nonpos_of_nonneg_of_nonpos h.le (show y-(-1)≤0 by linarith)]
    rw [c]; simp [clip,min_eq_right (show move q y≤1 by linarith),max_eq_left k]
  by_cases r : 1<y
  · have c : clip y=1 := by simp [clip,min_eq_left r.le]
    have k : 1 ≤ move q y := by rw [move,c]; linarith [mul_nonneg h.le (sub_nonneg.mpr r.le)]
    rw [c]; simp [clip,min_eq_left k]
  have c : clip y=y := by simp only [clip,min_eq_right (le_of_not_gt r),max_eq_right (le_of_not_gt l)]
  simp [move,c]

private theorem move_inv {q : ℝ} (h : 0<q) (y : ℝ) : move q⁻¹ (move q y) = y := by
  unfold move at *; change clip (move q y) + q⁻¹*(move q y-clip (move q y)) = _
  rw [clip_move h]; unfold move; field_simp; ring

private theorem height_move {q : ℝ} (h : 0<q) (y : ℝ) : height (move q y) = height y := by
  have eqn (z : ℝ) : height z = max 0 (clip z) := by unfold height clip; grind
  rw [eqn,eqn,clip_move h]

private theorem move_mono {q : ℝ} (h : 0<q) (h₁ : q≤1) : StrictMono (move q) := by
  intro x y hxy
  have hc : clip x ≤ clip y := max_le_max_left _ (min_le_min_left _ hxy.le)
  have xy := mul_lt_mul_of_pos_left hxy h
  have cc := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h₁)
  unfold move; linarith only [xy,cc]

private theorem move_neg (q y : ℝ) : move q (-y) = - move q y := by
  have c : clip (-y) = -clip y := by unfold clip; grind
  unfold move; rw [c]; ring

private theorem move_top {T : ℝ} (hT : 0 ≤ T) : move (scale T)⁻¹ T = min 2 T := by
  by_cases ht : T≤2
  · have k : scale T=1 := max_eq_left (by linarith)
    simp [move,k,min_eq_right ht]
  have c : clip T = 1 := by simp [clip,min_eq_left (show 1≤T by linarith)]
  have k : scale T = T-1 := max_eq_right (by linarith)
  rw [move,c,k,min_eq_left (le_of_not_ge ht),inv_mul_cancel₀ (show T - 1 ≠ 0 by linarith)]
  norm_num

def flattened (g : ℕ) (x y : ℝ) := move (scale (outerHeight g x))⁻¹ y
def expanded (g : ℕ) (x y : ℝ) := move (scale (outerHeight g x)) y

theorem flattened_expanded (g : ℕ) (x y : ℝ) : flattened g x (expanded g x y) = y :=
  move_inv (scale_pos _) _
theorem expanded_flattened (g : ℕ) (x y : ℝ) : expanded g x (flattened g x y) = y := by
  simpa [expanded,flattened] using move_inv (inv_pos.mpr (scale_pos (outerHeight g x))) y

theorem height_flat (g : ℕ) (x y : ℝ) : height (flattened g x y) = height y :=
  height_move (inv_pos.mpr (scale_pos _)) y

private theorem mem_outer (g : ℕ) (x y : ℝ) :
    0 ≤ outer g (x,y) ↔ |x|≤radius g ∧ |y|≤outerHeight g x := by
  let R := radius g
  have pos := radius_pos g
  change 0 ≤ R^2 - x^2 - y^2 ↔ |x|≤R ∧ |y|≤√(R^2-x^2)
  constructor
  · intro h; have hx : x^2≤R^2 := by linarith [sq_nonneg y]
    refine ⟨(sq_le_sq₀ (abs_nonneg x) pos.le).mp ((sq_abs x).symm ▸ hx),?_⟩
    apply Real.le_sqrt_of_sq_le; rw [sq_abs]; linarith
  · rintro ⟨h,k⟩
    have hx := (sq_le_sq₀ (abs_nonneg _) pos.le).mpr h; rw [sq_abs] at hx
    have hy := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr k
    rw [sq_abs,Real.sq_sqrt (sub_nonneg.mpr hx)] at hy; linarith

private theorem flat_bound (g : ℕ) (x y : ℝ) :
    |flattened g x y| ≤ capHeight g x ↔ |y| ≤ outerHeight g x := by
  let T := outerHeight g x
  let q := (scale T)⁻¹
  have h := move_mono (inv_pos.mpr (scale_pos T)) (inv_le_one_of_one_le₀ (le_max_left 1 (T-1)))
  change |move q y| ≤ min 2 T ↔ |y| ≤ T
  rw [← move_top (show 0≤T from Real.sqrt_nonneg _),abs_le,abs_le,← move_neg, h.le_iff_le,h.le_iff_le]

private theorem flat_hole (g : ℕ) (x y c : ℝ) :
    0 ≤ (x-c)^2 + (flattened g x y)^2-1 ↔ 0 ≤ (x-c)^2+y^2-1 := by
  by_cases thin : |y|≤1
  · simp [flattened,move,clip_eq thin]
  let q := (scale (outerHeight g x))⁻¹
  have h := move_mono (inv_pos.mpr (scale_pos (outerHeight g x))) (inv_le_one_of_one_le₀ (le_max_left ..))
  have keep : |move q y| > 1 := by
    have e : move q 1 = 1 := by simp [move,clip]
    apply lt_of_not_ge; rw [abs_le]; intro k
    apply thin
    rw [abs_le]
    exact ⟨h.le_iff_le.mp (by rw [move_neg,e]; exact k.1),h.le_iff_le.mp (by rw [e]; exact k.2)⟩
  have h₁ := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (abs_nonneg _)).mpr (le_of_lt (lt_of_not_ge thin))
  have h₂ := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (abs_nonneg _)).mpr keep.le
  rw [sq_abs] at h₁ h₂
  change 0 ≤ (x-c)^2 + (move q y)^2-1 ↔ _
  constructor <;> intro <;> nlinarith [sq_nonneg (x-c)]

/-- The actual cut floor with the outer top and bottom capped, so all hole
neighborhoods see the same outer levels ±2. -/
def capped (g : ℕ) : Set (Plane × (Fin g → Bank)) := {q |
  |q.1.1| ≤ radius g ∧ |q.1.2| ≤ capHeight g q.1.1 ∧
  ∀ j : Fin g, 0 ≤ hole j q.1 ∧ |(q.2 j:ℝ)|=height q.1.2 ∧
    0 ≤ (q.1.1-center j)*(q.2 j:ℝ)}

theorem capped_mem (g : ℕ) (x y : ℝ) (u : Fin g → Bank) :
    ((x,flattened g x y),u) ∈ capped g ↔
    (x,y) ∈ domain g ∧ ∀ j : Fin g, |(u j:ℝ)|=height y ∧ 0≤(x-center j)*(u j:ℝ) := by
  simp only [capped,mem_setOf_eq,flat_bound,height_flat,domain,hole,flat_hole,mem_outer]
  aesop

def capMap (g : ℕ) : C(floor g,capped g) := by
  refine ⟨fun q => ⟨((q.val.1.val.1,flattened g q.val.1.val.1 q.val.1.val.2),q.val.2),
    (capped_mem g _ _ _).mpr ⟨q.val.1.property,q.property⟩⟩,?_⟩
  apply Continuous.subtype_mk
  unfold flattened move clip scale outerHeight
  fun_prop (disch := intro _; exact (zero_lt_one.trans_le (le_max_left ..)).ne')

def uncap {g : ℕ} (q : capped g) : floor g := by
  let y := expanded g q.val.1.1 q.val.1.2
  have h := (capped_mem g q.val.1.1 y q.val.2).mp (by
    rw [show flattened g q.val.1.1 y = q.val.1.2 from flattened_expanded ..]
    exact q.property)
  exact ⟨(⟨(q.val.1.1,y),h.1⟩,q.val.2),h.2⟩

def capEquiv (g : ℕ) : floor g ≃ₜ capped g where
  toFun := capMap g
  invFun := uncap
  left_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ (by rfl)
    apply Subtype.ext
    exact Prod.ext (by rfl) (expanded_flattened ..)
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ (by rfl)
    exact Prod.ext (by rfl) (flattened_expanded ..)
  continuous_toFun := (capMap g).continuous
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.prodMk
    · apply Continuous.subtype_mk; unfold expanded move clip scale outerHeight; fun_prop
    · fun_prop

theorem cap_flat {g : ℕ} (i : Fin g) {x : ℝ} (h : |x-center i| ≤ 3/2) : capHeight g x = 2 := by
  have h₀ := center_pos i
  have h₁ := center_margin i
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have hc : (3:ℝ)≤center i := by unfold center; linarith [Nat.cast_nonneg i.val (α := ℝ)]
  have hx : 0 ≤ x := by linarith
  have gap : x+3/2 ≤ radius g := by linarith
  have hb := (sq_le_sq₀ (show 0≤x+3/2 by linarith) (radius_pos g).le).mpr gap
  unfold capHeight outerHeight; apply min_eq_left
  apply Real.le_sqrt_of_sq_le; nlinarith

theorem flat_strict {g : ℕ} {x y : ℝ} (hx : |x|≤radius g)
    (hk : |flattened g x y|<capHeight g x) : 0<outer g (x,y) := by
  let T := outerHeight g x
  let q := (scale T)⁻¹
  have h := move_mono (inv_pos.mpr (scale_pos T)) (inv_le_one_of_one_le₀ (le_max_left 1 (T-1)))
  change |move q y| < min 2 T at hk
  rw [← move_top (show 0≤T from Real.sqrt_nonneg _),abs_lt,← move_neg, h.lt_iff_lt,h.lt_iff_lt] at hk
  have hy := abs_lt.mpr hk
  have leSq := (sq_le_sq₀ (abs_nonneg _) (radius_pos g).le).mpr hx
  rw [sq_abs] at leSq
  have sq := (sq_lt_sq₀ (abs_nonneg _) (show 0≤T from Real.sqrt_nonneg _)).mpr hy
  rw [sq_abs,show T^2=(radius g)^2-x^2 from Real.sq_sqrt (sub_nonneg.mpr leSq)] at sq
  change 0<(radius g)^2-x^2-y^2; linarith

theorem flat_fixed {g : ℕ} {x y : ℝ} (h : |y|≤1) : flattened g x y=y := by
  simp [flattened,move,clip_eq h]

theorem flatten_on_disk {g : ℕ} (i : Fin g) (u : ℝ) (hu : -1≤u) :
    flattened g (center i) (VerticalDisk.ordinate i u)=(3+u)/2 := by
  have hc := cap_flat i (x:=center i) (by norm_num)
  have hT : 2≤VerticalDisk.top i := by
    change min 2 (VerticalDisk.top i)=2 at hc
    exact hc ▸ min_le_right 2 (VerticalDisk.top i)
  let a := VerticalDisk.ordinate i u
  have ha : 1≤a := by unfold a VerticalDisk.ordinate; nlinarith [mul_nonneg (show 0≤1+u by linarith) (VerticalDisk.width_pos i).le]
  have ec : clip a=1 := by simp [clip,min_eq_left ha]
  change move (max 1 (VerticalDisk.top i-1))⁻¹ a=_
  rw [max_eq_right (by linarith : 1≤VerticalDisk.top i-1),move,ec]
  dsimp [a,VerticalDisk.ordinate,VerticalDisk.width]
  field_simp [show VerticalDisk.top i - 1 ≠ 0 by linarith]
  ring

theorem flat_under_roof {g : ℕ} {x y : ℝ} (ho : 0<outer g (x,y)) :
    |x|<radius g ∧ |flattened g x y|<capHeight g x := by
  change 0<(radius g)^2-x^2-y^2 at ho
  have hx : |x|<radius g := (sq_lt_sq₀ (abs_nonneg _) (radius_pos g).le).mp (by rw [sq_abs]; linarith [sq_nonneg y])
  have hy : |y|<outerHeight g x := by
    apply (Real.lt_sqrt (abs_nonneg y)).mpr; rw [sq_abs]; linarith
  let T := outerHeight g x
  let q := (scale T)⁻¹
  have h := move_mono (inv_pos.mpr (scale_pos T)) (inv_le_one_of_one_le₀ (le_max_left 1 (T-1)))
  refine ⟨hx,?_⟩; change |move q y| < min 2 T
  rw [←move_top (show 0≤T from Real.sqrt_nonneg _),abs_lt,←move_neg,h.lt_iff_lt,h.lt_iff_lt]
  exact abs_lt.mp hy

theorem flat_hole_strict {g : ℕ} {x y : ℝ} (i : Fin g) (h : 0<hole i (x,y)) :
    0<hole i (x,flattened g x y) := by
  apply (show 0≤hole i (x,flattened g x y) from (flat_hole ..).mpr h.le).lt_of_ne
  intro eqn
  change 0=(x-center i)^2+(flattened g x y)^2-1 at eqn
  have bound : |flattened g x y|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith [sq_nonneg (x-center i)])
  have e : expanded g x (flattened g x y)=flattened g x y := by simp [expanded,move,clip_eq bound]
  rw [expanded_flattened] at e; rw [←e] at eqn
  exact h.ne' eqn.symm

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.capEquiv
