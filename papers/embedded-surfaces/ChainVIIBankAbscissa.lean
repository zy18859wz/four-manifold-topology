import ChainVIISlitDisk

/-! The axial coordinate separates the unsigned physical banks on the
explicit closed slit model for the polynomial surface. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedSlit
private theorem positiveLength (g : ℕ) (x : ℝ) : 0<rayLength g x := by
  have r : 2<radius g := by unfold radius; linarith [Nat.cast_nonneg (α:=ℝ) g]
  have pos : 0<4*x^2+(radius g)^2-4 := by nlinarith [sq_nonneg x,sq_nonneg (radius g-2)]
  have hs := Real.sq_sqrt pos.le
  have nonneg := Real.sqrt_nonneg (4*x^2+(radius g)^2-4)
  unfold rayLength
  by_contra! hn
  have h := mul_nonneg (show 0 ≤ 2*x-Real.sqrt (4*x^2+(radius g)^2-4) by linarith)
    (show 0 ≤ 2*x+Real.sqrt (4*x^2+(radius g)^2-4) by linarith)
  nlinarith [sq_nonneg (radius g-2)]

private theorem length_eqn (g : ℕ) (x : ℝ) :
    (rayLength g x)^2+4*x*rayLength g x+4=(radius g)^2 := by
  have r : 2<radius g := by unfold radius; linarith [Nat.cast_nonneg (α:=ℝ) g]
  unfold rayLength
  nlinarith [Real.sq_sqrt (show 0 ≤ 4*x^2+(radius g)^2-4 by nlinarith [sq_nonneg x,sq_nonneg (radius g-2)])]

private theorem rim_unit (p : Disk) (h : ‖p.val‖=1) : (unit p).val.1=p.val.re^2 := by
  have z : height p=0 := by simp [height,h]
  change (root p ^ 2).re=_
  simp [root,pow_two,Complex.mul_re,z]

theorem bank_abscissa (g : ℕ) (p q : Disk) (hp : ‖p.val‖=1) (hq : ‖q.val‖=1) :
    (folded g p).val.1=(folded g q).val.1 ↔
      |p.val.re|=|q.val.re| ∧ |p.val.im|=|q.val.im| := by
  change 2+rayLength g (unit p).val.1*(unit p).val.1=2+rayLength g (unit q).val.1*(unit q).val.1 ↔ _
  rw [rim_unit p hp,rim_unit q hq]
  have normeq (v : Disk) (h : ‖v.val‖=1) : v.val.re^2+v.val.im^2=1 := by
    have hv := Complex.sq_norm v.val
    rw [h,Complex.normSq_apply] at hv
    nlinarith
  constructor
  · intro eqn
    let x:=p.val.re^2
    let y:=q.val.re^2
    have t : rayLength g x*x=rayLength g y*y := add_left_cancel eqn
    have len : rayLength g x=rayLength g y := by
      apply (sq_eq_sq₀ (positiveLength g x).le (positiveLength g y).le).mp
      nlinarith only [length_eqn g x,length_eqn g y,t]
    have re : x=y := by rw [←len] at t; exact mul_left_cancel₀ (positiveLength g x).ne' t
    change p.val.re^2=q.val.re^2 at re
    have im : p.val.im^2=q.val.im^2 := by linarith [normeq p hp,normeq q hq]
    exact ⟨(sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using re),
      (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using im)⟩
  · rintro ⟨h,_⟩
    have v : p.val.re^2=q.val.re^2 := by rw [←sq_abs p.val.re,←sq_abs q.val.re,h]
    rw [v]
end EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedSlit
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedSlit.bank_abscissa
