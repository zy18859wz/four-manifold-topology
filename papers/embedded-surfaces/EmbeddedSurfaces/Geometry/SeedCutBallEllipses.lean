import EmbeddedSurfaces.Geometry.SeedCutBallBanks

/-! A global coordinate embedding of the cut ball in three-space in which
all marked faces, with their original disk parameters, are ordinary affine
ellipse disks in the same plane. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

private def paramAt (c X : ℝ) := max (-1) (min 1 (16*|X-c|-19))
private def weight (c X : ℝ) := min 1 (max 0 (4*(3/2-|X-c|)))
private def atBank {g : ℕ} (i : Fin g) (X : ℝ) :=
  VerticalDisk.width i * Real.sqrt (VerticalDisk.factor i (paramAt (center i) X))

private theorem atBank_pos {g : ℕ} (i : Fin g) (X : ℝ) : 0<atBank i X :=
  mul_pos (VerticalDisk.width_pos i) (Real.sqrt_pos.mpr (VerticalDisk.factor_pos i _ (le_max_left ..)))

private def multiplier {g : ℕ} (i : Fin g) (X : ℝ) :=
  (1-weight (center i) X)+weight (center i) X * atBank i X

private theorem weight_mem (c X : ℝ) : 0≤weight c X ∧ weight c X≤1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

private theorem multiplier_pos {g : ℕ} (i : Fin g) (X : ℝ) : 0<multiplier i X := by
  unfold multiplier
  obtain ⟨a,b⟩ := weight_mem (center i) X
  rcases a.eq_or_lt with e|e
  · rw [←e]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (mul_pos e (atBank_pos i X))

@[local fun_prop] private theorem multiplier_cont {g : ℕ} (i : Fin g) : Continuous (multiplier i) := by
  unfold multiplier weight atBank paramAt VerticalDisk.factor VerticalDisk.ordinate hole
  fun_prop

def scaleAt (g : ℕ) (X : ℝ) := ∏ i : Fin g, multiplier i X
theorem scaleAt_pos (g : ℕ) (X : ℝ) : 0<scaleAt g X := Finset.prod_pos fun i _ => multiplier_pos i X
theorem scaleAt_cont (g : ℕ) : Continuous (scaleAt g) := by
  unfold scaleAt; fun_prop (disch := exact multiplier_cont _)

private theorem bank_distance {g : ℕ} (i : Fin g) (b : Bool) {u : ℝ} (hu : -1≤u) :
    |bankX i b u-center i|=(19+u)/16 := by
  have hp : 0≤(19+u)/16 := by linarith
  cases b <;> simp [bankX,abs_of_nonneg hp]

theorem scale_bank {g : ℕ} (i : Fin g) (b : Bool) {u : ℝ} (hu : |u|≤1) :
    scaleAt g (bankX i b u)=VerticalDisk.width i * Real.sqrt (VerticalDisk.factor i u) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  have dist := bank_distance i b lo
  have nearI : near (bankX i b u) i := by unfold near; rw [dist]; linarith
  have other (j : Fin g) (neq : j≠i) : multiplier j (bankX i b u)=1 := by
    have n : ¬near (bankX i b u) j := fun h => neq (near_unique h nearI)
    have hr : 3/2 ≤ |bankX i b u-center j| := le_of_not_gt n
    have w : weight (center j) (bankX i b u)=0 := by
      unfold weight; rw [max_eq_left (by linarith : 4*(3/2-|bankX i b u-center j|)≤0)]; norm_num
    simp [multiplier,w]
  unfold scaleAt; rw [Finset.prod_eq_single i (fun j _ => other j) (by simp)]
  have w : weight (center i) (bankX i b u)=1 := by
    unfold weight; rw [dist]; apply min_eq_left; apply le_max_of_le_right; linarith
  have p : paramAt (center i) (bankX i b u)=u := by
    unfold paramAt; rw [dist,show 16*((19+u)/16)-19=u by ring,min_eq_right hi,max_eq_right lo]
  simp [multiplier,w,atBank,p]

def normalizeCoordinates (g : ℕ) : (Plane × ℝ) ≃ₜ (Plane × ℝ) where
  toFun p := ((p.1.1,p.1.2-topHeight g p.1.1),p.2/scaleAt g p.1.1)
  invFun p := ((p.1.1,p.1.2+topHeight g p.1.1),p.2*scaleAt g p.1.1)
  left_inv p := Prod.ext (Prod.ext rfl (sub_add_cancel ..)) (div_mul_cancel₀ _ (scaleAt_pos ..).ne')
  right_inv p := Prod.ext (Prod.ext rfl (add_sub_cancel_right ..)) (mul_div_cancel_right₀ _ (scaleAt_pos ..).ne')
  continuous_toFun := by
    have s := scaleAt_cont g; have t := top_cont g
    fun_prop (disch := intro _; exact (scaleAt_pos ..).ne')
  continuous_invFun := by have s := scaleAt_cont g; have t := top_cont g; fun_prop

def normalized (g : ℕ) : C(model g,Plane × ℝ) :=
  (⟨normalizeCoordinates g,(normalizeCoordinates g).continuous⟩ : C(Plane × ℝ,Plane × ℝ)).comp (openCoordinates g)

theorem normalized_embedding (g : ℕ) : IsClosedEmbedding (normalized g) := by
  apply (normalized g).continuous.isClosedEmbedding
  intro p q h
  have e := (normalizeCoordinates g).injective h
  have ex := congrArg Prod.fst e
  change (openEquiv g ((capEquiv g) (planarPoint p))).val=(openEquiv g ((capEquiv g) (planarPoint q))).val at ex
  have ef := (capEquiv g).injective ((openEquiv g).injective (Subtype.ext ex))
  have ez : (openCoordinates g p).2=(openCoordinates g q).2 := congrArg Prod.snd e
  exact (verticalEquiv g).injective (Subtype.ext (Prod.ext ef ez))

theorem exact_top {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    topHeight g (bankX i b w.val.1)=(3+w.val.1)/2 := by
  have eqn := congrArg Prod.fst (face_coordinates i b w)
  change (openCoordinates g (face i b w)).1=bankPoint i b w.val.1 at eqn
  have h : bankPoint i b w.val.1 ∈ opened g := by rw [←eqn]; exact (openEquiv g ((capEquiv g) (planarPoint (face i b w)))).property
  have hi := ((opened_iff ..).mp h).2.2
  have lo := (le_top.mp (le_refl (topHeight g (bankX i b w.val.1)))).2 i
  have H := VerticalDisk.parameter_bound w.property
  rw [bank_distance i b H] at lo
  have hp : 1≤(19+w.val.1)/16 := by linarith
  have hs : 1-((19+w.val.1)/16)^2≤0 := by nlinarith [sq_nonneg ((19+w.val.1)/16-1)]
  rw [Stretch.notch,max_eq_right (sub_nonneg.mpr hp),Real.sqrt_eq_zero_of_nonpos hs,sub_zero] at lo
  change (3+w.val.1)/2≤topHeight g (bankX i b w.val.1) at hi
  linarith

/-- Every mark on the cut ball, in one coordinate system, is the affine
image of the usual closed unit disk, with the original disk parameter. -/
theorem normalized_face {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    normalized g (face i b w)=((bankX i b w.val.1,0),w.val.2) := by
  change normalizeCoordinates g (openCoordinates g (face i b w))=_
  rw [face_coordinates]
  change ((bankX i b w.val.1,(3+w.val.1)/2-topHeight g (bankX i b w.val.1)),
      VerticalDisk.width i*Real.sqrt (VerticalDisk.factor i w.val.1)*w.val.2/scaleAt g (bankX i b w.val.1))=_
  have hw := w.property; change w.val.1^2+w.val.2^2≤1 at hw
  have hu : |w.val.1|≤1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith [sq_nonneg w.val.2])
  rw [exact_top i b w,sub_self,scale_bank i b hu,mul_comm _ w.val.2,mul_div_cancel_right₀ _ (mul_pos (VerticalDisk.width_pos i) (Real.sqrt_pos.mpr (VerticalDisk.factor_pos i _ (abs_le.mp hu).1))).ne']

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.normalized_embedding
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.normalized_face
