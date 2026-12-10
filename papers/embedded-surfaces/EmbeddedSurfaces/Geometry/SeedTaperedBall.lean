import EmbeddedSurfaces.Geometry.SeedTaperedRegion
import EmbeddedSurfaces.Geometry.SeedHeightBall
import EmbeddedSurfaces.Topology.ParametrizedGauge

/-! A radial homeomorphism of the tapered polygonal solid onto a cube.
The unit-height roof is preserved with its full two coordinates. -/
noncomputable section
open Set EmbeddedSurfaces.Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

private def loss (a b y : ℝ) : ℝ := |y| - max 0 y*a - max 0 (-y)*b
private theorem loss_bounds {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (y : ℝ) : 0 ≤ loss a b y ∧ loss a b y ≤ |y| := by
  rcases le_total 0 y with hy|hy
  · simp only [loss, abs_of_nonneg hy, max_eq_right hy, max_eq_left (neg_nonpos.mpr hy),
      zero_mul, sub_zero]
    constructor <;> nlinarith [mul_nonneg hy ha.1, mul_nonneg hy (sub_nonneg.mpr ha.2)]
  · simp only [loss, abs_of_nonpos hy, max_eq_left hy, max_eq_right (neg_nonneg.mpr hy),
      zero_mul, sub_zero]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.mpr hy) hb.1,
      mul_nonneg (neg_nonneg.mpr hy) (sub_nonneg.mpr hb.2)]

private theorem loss_scale (a b y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    loss a b (r*y) = r*loss a b y := by
  have hmax (w : ℝ) : max 0 (r*w)= r*max 0 w := by rw [mul_max_of_nonneg _ _ hr, mul_zero]
  rw [loss,loss,abs_mul,abs_of_nonneg hr,hmax,←mul_neg,hmax]
  ring

private def sliceGauge (g : ℕ) (A B : C(Axis g,ℝ))
    (hA : ∀ x, A x ∈ Icc (0:ℝ) 1) (hB : ∀ x, B x ∈ Icc (0:ℝ) 1) :
    ParametrizedGauge (Axis g) Plane where
  value := ⟨fun q => max |q.2.1| (|q.2.2|+loss (A q.1) (B q.1) q.2.1), by unfold loss; fun_prop⟩
  lower p v := by
    change max ‖v.1‖ ‖v.2‖ ≤ max |v.1| (|v.2|+loss (A p) (B p) v.1)
    simp only [Real.norm_eq_abs]
    exact max_le_max_left _ (le_add_of_nonneg_right (loss_bounds (hA p) (hB p) _).1)
  upper p v := by
    change max |v.1| (|v.2|+loss (A p) (B p) v.1) ≤ 2*max ‖v.1‖ ‖v.2‖
    simp only [Real.norm_eq_abs]
    have h1 := le_max_left |v.1| |v.2|
    have h2 := le_max_right |v.1| |v.2|
    have h3 := (loss_bounds (hA p) (hB p) v.1).2
    exact max_le (by linarith [abs_nonneg v.1]) (by linarith)
  positive_smul p v r hr := by
    change max |r*v.1| (|r*v.2|+loss (A p) (B p) (r*v.1)) = r*_
    rw [abs_mul,abs_mul,abs_of_nonneg hr,loss_scale _ _ _ hr,←mul_add,←mul_max_of_nonneg _ _ hr]
    rfl

private abbrev Tapered (g : ℕ) := {p : Axis g × Plane // ‖p.2‖ ≤ taper g p.1}

private theorem slice_iff (g : ℕ) (A B : C(Axis g,ℝ)) (hA hB) (p : Axis g × Plane) :
    (sliceGauge g A B hA hB).value p ≤ taper g p.1 ↔ p ∈ polyBody g A B := by
  change max |p.2.1| (|p.2.2|+loss (A p.1) (B p.1) p.2.1) ≤ taper g p.1 ↔ |p.2.1| ≤ taper g p.1 ∧ |p.2.2| ≤ taper g p.1 - |p.2.1| + max 0 p.2.1 * A p.1 + max 0 (-p.2.1) * B p.1
  rw [max_le_iff]
  unfold loss
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩

private def sliceEquiv (g : ℕ) (A B : C(Axis g,ℝ)) (hA : ∀ x, A x ∈ Icc (0:ℝ) 1) (hB : ∀ x, B x ∈ Icc (0:ℝ) 1) :
    polyBody g A B ≃ₜ Tapered g := by
  let G := sliceGauge g A B hA hB
  exact {
    toFun := fun q => ⟨G.equiv q.1, (G.norm_expand ..).trans_le ((slice_iff ..).mpr q.2)⟩
    invFun := fun q => ⟨G.equiv.symm q.1, (slice_iff ..).mp ((G.val_shrink ..).trans_le q.2)⟩
    left_inv := fun q => Subtype.ext (G.equiv.left_inv q.1)
    right_inv := fun q => Subtype.ext (G.equiv.right_inv q.1)
    continuous_toFun := (G.equiv.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (G.equiv.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private def yz (p : Plane × ℝ) : ℝ := max |p.1.2| |p.2|
private theorem yz_nonneg (p : Plane × ℝ) : 0 ≤ yz p :=
  (abs_nonneg _).trans (le_max_left ..)
private theorem norm_eq (p : Plane × ℝ) : ‖p‖ = max |p.1.1| (yz p) := by
  simp [Prod.norm_def,Real.norm_eq_abs,yz,max_assoc]
private theorem radius_one (g : ℕ) : 1 ≤ radius g := by
  unfold radius
  linarith [Nat.cast_nonneg (α:=ℝ) g]

private def capGauge (g : ℕ) : ParametrizedGauge Unit (Plane × ℝ) where
  value := ⟨fun q => max (yz q.2) (|q.2.1.1| + yz q.2 / radius g),by unfold yz; fun_prop⟩
  lower _ v := by
    rw [norm_eq]
    exact max_le ((le_add_of_nonneg_right (div_nonneg (yz_nonneg _) (radius_pos g).le)).trans
      (le_max_right ..)) (le_max_left ..)
  upper _ v := by
    rw [norm_eq]
    change max (yz v) (|v.1.1|+yz v/radius g) ≤ 2*max |v.1.1| (yz v)
    have h1 := le_max_left |v.1.1| (yz v)
    have h2 := le_max_right |v.1.1| (yz v)
    have h3 := div_le_self (yz_nonneg v) (radius_one g)
    exact max_le (by linarith [yz_nonneg v]) (by linarith)
  positive_smul _ v r hr := by
    have hy : yz (r • v)=r*yz v := by
      change max |r*v.1.2| |r*v.2| = r*max _ _
      rw [abs_mul,abs_mul,abs_of_nonneg hr,mul_max_of_nonneg _ _ hr]
    change max (yz (r • v)) (|r*v.1.1|+yz (r • v)/radius g) = r*max (yz v) (|v.1.1| + yz v/radius g)
    rw [hy,abs_mul,abs_of_nonneg hr,mul_max_of_nonneg _ _ hr,mul_add,mul_div_assoc]

private abbrev Cap (g : ℕ) := {p : Plane × ℝ // (capGauge g).value ((),p) ≤ 1}

private theorem cap_iff (g : ℕ) (p : Plane × ℝ) :
    (capGauge g).value ((),p) ≤ 1 ↔ yz p ≤ 1 ∧ yz p ≤ radius g - |p.1.1| * radius g := by
  change max (yz p) (|p.1.1| + yz p/radius g) ≤ 1 ↔ _
  rw [max_le_iff]
  refine and_congr_right fun _ => ?_
  rw [←le_sub_iff_add_le', div_le_iff₀ (radius_pos g)]
  ring_nf

private def normalize (g : ℕ) : Tapered g ≃ₜ Cap g where
  toFun q := ⟨((q.1.1.val /radius g, q.1.2.1), q.1.2.2), by
    apply (cap_iff ..).mpr
    have h := q.2
    change max ‖q.1.2.1‖ ‖q.1.2.2‖ ≤ min 1 _ at h
    simpa [yz,Real.norm_eq_abs,abs_div,abs_of_pos (radius_pos g),
      div_mul_cancel₀ _ (radius_pos g).ne',le_min_iff] using h⟩
  invFun q := by
    let x := q.1.1.1 * radius g
    have h := (cap_iff ..).mp q.2
    have hx : |x| ≤ radius g := by
      dsimp [x]
      rw [abs_mul,abs_of_pos (radius_pos g)]
      linarith [h.2,yz_nonneg q.1]
    exact ⟨(⟨x,abs_le.mp hx⟩,(q.1.1.2,q.1.2)),by
      change max ‖q.1.1.2‖ ‖q.1.2‖ ≤ min 1 (radius g - |x|)
      simp only [Real.norm_eq_abs,le_min_iff,x,abs_mul,abs_of_pos (radius_pos g)]
      exact h⟩
  left_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    exact div_mul_cancel₀ _ (radius_pos g).ne'
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    refine Prod.ext ?_ rfl
    exact mul_div_cancel_right₀ _ (radius_pos g).ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk; fun_prop
    · fun_prop

private def capToCube (g : ℕ) : Cap g ≃ₜ HeightBall.Cube := by
  let G := capGauge g
  have expand_cont : Continuous (fun q : Cap g => G.expand () q.val) :=
    G.continuous_expand.comp (f := fun q : Cap g => ((),q.val))
      (continuous_const.prodMk continuous_subtype_val)
  have shrink_cont : Continuous (fun q : HeightBall.Cube => G.shrink () q.val) :=
    G.continuous_shrink.comp (f := fun q : HeightBall.Cube => ((),q.val))
      (continuous_const.prodMk continuous_subtype_val)
  exact {
    toFun := fun q => ⟨G.expand () q.val,by
      apply mem_closedBall_zero_iff.mpr
      rw [G.norm_expand]; exact q.property⟩
    invFun := fun q => ⟨G.shrink () q.val,by
      change G.value (_,_) ≤ _
      rw [G.val_shrink]
      exact mem_closedBall_zero_iff.mp q.property⟩
    left_inv := fun q => Subtype.ext (G.shrink_expand ..)
    right_inv := fun q => Subtype.ext (G.expand_shrink ..)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact expand_cont
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact shrink_cont }

/-- The full tapered polygonal solid, including degenerate end fibers, is a cube. -/
def polyEquiv (g : ℕ) (A B : C(Axis g,ℝ))
    (hA : ∀ x, A x ∈ Icc (0:ℝ) 1) (hB : ∀ x, B x ∈ Icc (0:ℝ) 1) :
    polyBody g A B ≃ₜ HeightBall.Cube :=
  ((sliceEquiv g A B hA hB).trans (normalize g)).trans (capToCube g)

/-- The entire marked top strip has explicit coordinates. -/
theorem polyEquiv_roof (g : ℕ) (A B : C(Axis g,ℝ))
    (hA : ∀ x, A x ∈ Icc (0:ℝ) 1) (hB : ∀ x, B x ∈ Icc (0:ℝ) 1)
    (q : polyBody g A B) (hq : q.val.2.1=1) :
    (polyEquiv g A B hA hB q).val = ((q.val.1.val / radius g,1),q.val.2.2) := by
  let G := sliceGauge g A B hA hB
  have h₀ := q.property
  have h₁ := (slice_iff g A B hA hB q.val).mpr h₀
  have ht : taper g q.1.1 ≤ 1 := min_le_left .. 
  have hn : ‖q.1.2‖=1 := by
    apply le_antisymm ((G.lower ..).trans (h₁.trans ht))
    change 1 ≤ max ‖q.1.2.1‖ _
    rw [hq, norm_one]
    exact le_max_left .. 
  have hfix : G.expand q.1.1 q.1.2=q.1.2 := G.expand_fixed (le_antisymm ((h₁.trans ht).trans_eq hn.symm) (G.lower ..))
  let p := (normalize g) (sliceEquiv g A B hA hB q)
  have he : p.val=((q.1.1.val/radius g,1),q.1.2.2) := by
    change ((q.1.1.val/radius g,(G.expand q.1.1 q.1.2).1),(G.expand q.1.1 q.1.2).2) = _
    rw [hfix,hq]
  have hlow : 1 ≤ ‖p.val‖ := by
    rw [he,norm_eq]
    apply le_trans _ (le_max_right ..)
    exact le_trans (by norm_num : 1 ≤ |(1:ℝ)|) (le_max_left ..)
  have hone : ‖p.val‖=1 := le_antisymm (((capGauge g).lower _ _).trans p.2) hlow
  change (capGauge g).expand () p.val=_
  rw [(capGauge g).expand_fixed (le_antisymm (p.2.trans_eq hone.symm) ((capGauge g).lower ..))]
  exact he

/-- Strict polygonal inequalities give an interior point of the image cube. -/
theorem polyEquiv_inner (g : ℕ) (A B : C(Axis g,ℝ))
    (hA : ∀ x, A x ∈ Icc (0:ℝ) 1) (hB : ∀ x, B x ∈ Icc (0:ℝ) 1)
    (q : polyBody g A B) (_hX : |q.val.1.val| < radius g)
    (hY : |q.val.2.1| < taper g q.val.1)
    (hZ : |q.val.2.2| < taper g q.val.1 - |q.val.2.1| +
      max 0 q.val.2.1 * A q.val.1 + max 0 (-q.val.2.1) * B q.val.1) :
    ‖(polyEquiv g A B hA hB q).val‖ < 1 := by
  let G := sliceGauge g A B hA hB
  let v := G.expand q.1.1 q.1.2
  have hv : ‖v‖ < taper g q.1.1 := by
    rw [show ‖v‖=G.value (q.1.1,q.1.2) from G.norm_expand ..]
    change max |q.1.2.1| (|q.1.2.2| + loss (A q.1.1) (B q.1.1) q.1.2.1) < _
    apply max_lt hY
    unfold loss
    linarith
  let p : Plane × ℝ := ((q.1.1.val/radius g,v.1),v.2)
  change ‖(capGauge g).expand () p‖ < 1
  rw [ParametrizedGauge.norm_expand]
  change max (yz p) (|q.1.1.val/radius g| + yz p/radius g) < 1
  have hy : yz p=‖v‖ := by simp [p,yz,Prod.norm_def,Real.norm_eq_abs]
  rw [hy,abs_div,abs_of_pos (radius_pos g),←add_div]
  apply max_lt (hv.trans_le (min_le_left ..))
  apply (div_lt_one (radius_pos g)).mpr
  linarith [hv.trans_le (min_le_right ..)]

/-- A strict interior cube point has strictly less than the polygonal fiber height. -/
theorem polyEquiv_reflect_height (g : ℕ) (A B : C(Axis g,ℝ)) (hA hB)
    (q : polyBody g A B) (hq : ‖(polyEquiv g A B hA hB q).val‖<1) :
    |q.val.2.2| < taper g q.val.1 - |q.val.2.1| +
      max 0 q.val.2.1 * A q.val.1 + max 0 (-q.val.2.1) * B q.val.1 := by
  let G := sliceGauge g A B hA hB
  let v := G.expand q.1.1 q.1.2
  let p : Plane × ℝ := ((q.1.1.val/radius g,v.1),v.2)
  change ‖(capGauge g).expand () p‖ < 1 at hq
  rw [ParametrizedGauge.norm_expand] at hq
  change max (yz p) (|q.1.1.val/radius g| + yz p/radius g) < 1 at hq
  have hy : yz p=‖v‖ := by simp [p,yz,Prod.norm_def,Real.norm_eq_abs]
  rw [hy,abs_div,abs_of_pos (radius_pos g),←add_div,max_lt_iff,div_lt_one (radius_pos g)] at hq
  have bound : ‖v‖<taper g q.1.1 := lt_min hq.1 (by linarith only [hq.2])
  rw [show ‖v‖=G.value (q.1.1,q.1.2) from G.norm_expand ..] at bound
  change max |q.1.2.1| (|q.1.2.2|+loss (A q.1.1) (B q.1.1) q.1.2.1) < _ at bound
  have hi := (max_lt_iff.mp bound).2
  unfold loss at hi
  linarith only [hi]

end EmbeddedSurfaces.Geometry.Seed.CutBall
