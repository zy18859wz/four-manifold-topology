import EmbeddedSurfaces.Geometry.SeedFaceSwap
import EmbeddedSurfaces.Geometry.SeedProductMarking

/-! Exchanges the middle two marked disks of each complete handle pair on
the common cube face. Each exchange is a translation in the marked disks. -/
noncomputable section
open Set
namespace EmbeddedSurfaces.Geometry.Seed.BankPermutation
open ProductMarking

/-- The first marking read in the physical row before the exchanges. -/
def oldCenter {g : ℕ} (i : Fin g) (b : Bool) : ℝ :=
  48*(i.val:ℝ)+29+(if b then 38 else 0)

private def mid (j : ℕ) := 96*j+72

private def frame (j : ℕ) : ℂ ≃ₜ ℂ where
  toFun z := (z-mid j)/5
  invFun z := 5*z+mid j
  left_inv z := by ring
  right_inv z := by ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def exchange (j : ℕ) : ℂ ≃ₜ ℂ :=
  ((frame j).trans FaceSwap.swap).trans (frame j).symm

private theorem fixed (j : ℕ) (z : ℂ) (far : 10 ≤ ‖z-(mid j:ℂ)‖) : exchange j z = z := by
  change 5 * FaceSwap.swap ((z-mid j)/5) + mid j = z
  rw [FaceSwap.swap_fixed]
  · ring
  · rw [norm_div]
    norm_num
    linarith

private theorem moved (j : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    exchange j ((mid j:ℂ)-5+u) = (mid j:ℂ)+5+u ∧
    exchange j ((mid j:ℂ)+5+u) = (mid j:ℂ)-5+u := by
  have hh : ‖u/5‖ ≤ 1/4 := by rw [norm_div]; norm_num; linarith
  constructor
  · change 5 * FaceSwap.swap (((mid j:ℂ)-5+u-mid j)/5) + mid j = _
    rw [show (((mid j:ℂ)-5+u-mid j)/5) = -1+u/5 by ring,FaceSwap.left_disk _ hh]
    ring
  · change 5 * FaceSwap.swap (((mid j:ℂ)+5+u-mid j)/5) + mid j = _
    rw [show (((mid j:ℂ)+5+u-mid j)/5) = 1+u/5 by ring,FaceSwap.right_disk _ hh]
    ring

private theorem farCenter (j c : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1)
    (h : c+11 ≤ mid j ∨ mid j+11 ≤ c) : exchange j ((c:ℂ)+u) = c+u := by
  apply fixed
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re,Complex.add_re,Complex.natCast_re]
  have bounds := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  rcases h with h|h
  · have h' : (c:ℝ)+11 ≤ mid j := by exact_mod_cast h
    exact le_trans (by linarith : 10 ≤ -((c:ℝ)+u.re-mid j)) (neg_le_abs _)
  · have h' : (mid j:ℝ)+11 ≤ c := by exact_mod_cast h
    exact le_trans (by linarith : 10 ≤ (c:ℝ)+u.re-mid j) (le_abs_self _)

private def firstExchanges : ℕ → ℂ ≃ₜ ℂ
  | 0 => .refl _
  | n+1 => (firstExchanges n).trans (exchange n)

private def newOffset (d : ℕ) := if d=67 then 77 else if d=77 then 67 else d
private def physical (j d : ℕ) := 96*j+d

private theorem step_here (j d : ℕ) (hd : d=29 ∨ d=67 ∨ d=77 ∨ d=115) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    exchange j ((physical j d:ℂ)+u) = (physical j (newOffset d):ℂ)+u := by
  have h := moved j u hu
  rcases hd with rfl|rfl|rfl|rfl
  · exact farCenter _ _ _ hu (Or.inl (by unfold physical mid; omega))
  · convert h.1 using 1 <;> simp [newOffset,physical,mid] <;> ring
  · convert h.2 using 1 <;> simp [newOffset,physical,mid] <;> ring
  · exact farCenter _ _ _ hu (Or.inr (by unfold physical mid; omega))

set_option maxHeartbeats 850000 in
private theorem firstExchanges_action (n j d : ℕ) (hd : d=29 ∨ d=67 ∨ d=77 ∨ d=115) (u : ℂ)
    (hu : ‖u‖ ≤ 1) :
    firstExchanges n ((physical j d:ℂ)+u) = (physical j (if j<n then newOffset d else d):ℂ)+u := by
  induction n with
  | zero => simp [firstExchanges]
  | succ n ih =>
    change exchange n (firstExchanges n ((physical j d:ℂ)+u)) = (physical j (if j<n+1 then newOffset d else d):ℂ)+u
    rw [ih]
    by_cases hj : j=n
    · subst j; simp only [lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true]
      exact step_here _ _ hd _ hu
    · have ht : j<n+1 ↔ j<n := by omega
      simp only [ht]
      apply farCenter _ _ _ hu
      have hs : 29 ≤ (if j<n then newOffset d else d) ∧ (if j<n then newOffset d else d) ≤ 115 := by
        rcases hd with rfl|rfl|rfl|rfl <;> split_ifs <;> decide
      unfold physical mid
      omega

/-- The prescribed disjoint exchanges, leaving the last odd handle in place. -/
def permute (g : ℕ) := firstExchanges (g/2)

private def offset (i : ℕ) (b : Bool) :=
  if i%2=0 then (if b then 67 else 29) else (if b then 115 else 77)

private theorem old_offset {g : ℕ} (i : Fin g) (b : Bool) :
    oldCenter i b = (physical (i.val/2) (offset i.val b) : ℝ) := by
  have h : 48*i.val+29+(if b then 38 else 0) = physical (i.val/2) (offset i.val b) := by
    unfold physical offset
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega
  unfold oldCenter
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> exact_mod_cast h

private theorem new_offset {g : ℕ} (i : Fin g) (b : Bool) :
    position (slot i b) = physical (i.val/2) (if i.val/2 < g/2 then newOffset (offset i.val b) else offset i.val b) := by
  unfold position slot physical offset newOffset
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega

/-- The whole unit disk at each physical bank center is carried by translation
to its specified slot. Its complex displacement is unchanged. -/
theorem permute_bank {g : ℕ} (i : Fin g) (b : Bool) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    permute g ((oldCenter i b : ℂ)+u) = (position (slot i b):ℂ)+u := by
  rw [old_offset,Complex.ofReal_natCast,new_offset]
  apply firstExchanges_action _ _ _ _ _ hu
  cases b <;> unfold offset <;> split <;> decide

/-- The homeomorphism fixes the entire complement of the physical row box. -/
theorem permute_outside (g : ℕ) (z : ℂ) (h : ¬(|z.re| ≤ 16*radius g ∧ |z.im| ≤ 16)) :
    permute g z=z := by
  have fix (j : ℕ) (hj : j<g/2) : exchange j z = z := by
    apply fixed
    by_contra! hn
    apply h
    have hx := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hn)
    have hy := (Complex.abs_im_le_norm _).trans_lt hn
    simp only [Complex.sub_re,Complex.natCast_re,Complex.sub_im,Complex.natCast_im,sub_zero] at hx hy
    have bound : mid j + 10 ≤ 48*(g+1) := by unfold mid; omega
    have br : (mid j:ℝ)+10 ≤ 48*((g:ℝ)+1) := by exact_mod_cast bound
    constructor
    · apply abs_le.mpr
      unfold radius
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (mid j),Nat.cast_nonneg (α:=ℝ) g]
    · linarith
  have aux (n : ℕ) (hn : n≤g/2) : firstExchanges n z=z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change exchange n (firstExchanges n z)=z
      rw [ih (by omega),fix _ (by omega)]
  exact aux _ le_rfl

end EmbeddedSurfaces.Geometry.Seed.BankPermutation
