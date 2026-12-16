module

public import Brunnian.Bing.Joining
public import Brunnian.Geometry.Cone

/-!
# An explicit homeomorphism from the solid cylinder to the closed ball

Write r for the squared planar radius and t for the squared height.
The new squared coordinates are r(1−t/2) and t(1−r/2). Their sum is
1−(1−r)(1−t), and they have the same difference as r and t.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.BarMap
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

theorem strict {r t a b : ℝ} (hr : r ≤ 1) (ht : t ≤ 1) (lt : a < r)
    (e : r - t = a - b) : a * (1 - b/2) < r * (1 - t/2) := by
  have h : 0 < (r-a) * (2-a-t) := by
    apply mul_pos <;> linarith
  nlinarith [congrArg (fun z : ℝ => a*z) e]

theorem unique {r t a b : ℝ} (hr : r ≤ 1) (ht : t ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (u : r * (1-t/2) = a * (1-b/2)) (v : t * (1-r/2) = b * (1-a/2)) :
    r = a ∧ t = b := by
  have e : r-t = a-b := by linarith
  have eq : r = a := le_antisymm
    (le_of_not_gt fun lt => u.symm.not_lt (strict hr ht lt e))
    (le_of_not_gt fun lt => u.not_lt (strict ha hb lt e.symm))
  exact ⟨eq,by linarith⟩

theorem solve {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    ∃ r ∈ Times, ∃ t ∈ Times, r * (1-t/2) = u ∧ t * (1-r/2) = v := by
  let f (z : ℝ) := 2*z - (u+z)*(v+z)
  let m := min (1-u) (1-v)
  have hm : 0 ≤ m := le_min (by linarith) (by linarith)
  have hi : 0 ≤ f m := by
    unfold f m
    rcases min_choice (1-u) (1-v) with a|a <;> rw [a] <;> linarith
  have cf : Continuous f := by unfold f; fun_prop
  have lo : f 0 ≤ 0 := by simpa [f] using mul_nonneg hu hv
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc hm cf.continuousOn ⟨lo,hi⟩
  have u' := hz.2.trans (min_le_left (1-u) (1-v))
  have v' := hz.2.trans (min_le_right (1-u) (1-v))
  unfold f at hf
  refine ⟨u+z,⟨add_nonneg hu hz.1,by linarith⟩,v+z,⟨add_nonneg hv hz.1,by linarith⟩,?_,?_⟩ <;>
    linarith

def a (x : V) := x 0 ^ 2 + x 1 ^ 2
def b (x : V) := x 2 ^ 2
def k (r : ℝ) := √(1-r/2)
def bend (x : V) := pt (k (b x) * x 0) (k (b x) * x 1) (k (a x) * x 2) 0 0

variable {x y : V} {r t : ℝ}

theorem range (hr : r ≤ 1) : 0 < k r := sqrt_pos.mpr (by linarith)
theorem sq (hr : r ≤ 1) : k r ^ 2 = 1-r/2 := sq_sqrt (by linarith)

theorem plane3 (u v z : ℝ) : pt u v z 0 0 ∈ plane 3 := by
  intro i hi
  unfold pt
  split_ifs <;> first | rfl | omega

theorem on_bar (hx : x ∈ bar) : x ∈ plane 3 ∧ a x ≤ 1 ∧ b x ≤ 1 := by
  obtain ⟨t,ht,y,hy,rfl⟩ := hx
  refine ⟨plane3 _ _ _,?_,?_⟩
  · change y 0 ^ 2 + y 1 ^ 2 ≤ 1
    rw [← squareSum02]
    exact hy.2
  · change t ^ 2 ≤ 1
    nlinarith [ht.1,ht.2]

theorem coordinates (hx : x ∈ bar) :
    a (bend x) = a x * (1 - b x / 2) ∧ b (bend x) = b x * (1 - a x / 2) := by
  obtain ⟨_,u,v⟩ := on_bar hx
  constructor
  · change (k (b x) * x 0)^2 + (k (b x) * x 1)^2 = _
    rw [mul_pow,mul_pow,sq v]
    unfold a
    ring
  change (k (a x) * x 2)^2 = _
  rw [mul_pow,sq u]
  unfold b
  ring

theorem radius (hx : x ∈ bar) :
    squareSum 0 3 (bend x) = 1 - (1-a x)*(1-b x) := by
  rw [sq3]
  change a (bend x) + b (bend x) = _
  rw [(coordinates hx).1,(coordinates hx).2]
  ring

theorem maps : MapsTo bend bar (disk 3) := by
  intro x hx
  obtain ⟨_,u,v⟩ := on_bar hx
  refine ⟨plane3 _ _ _,?_⟩
  rw [radius hx]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v))

theorem inj : InjOn bend bar := by
  intro x hx y hy e
  obtain ⟨px,hx₁,hx₂⟩ := on_bar hx
  obtain ⟨py,hy₁,hy₂⟩ := on_bar hy
  obtain ⟨u,v⟩ := unique hx₁ hx₂ hy₁ hy₂
    ((coordinates hx).1.symm.trans ((congrArg a e).trans (coordinates hy).1))
    ((coordinates hx).2.symm.trans ((congrArg b e).trans (coordinates hy).2))
  have h (i : Fin 10) := congrFun e i
  have p : k (b x) * x 0 = k (b y) * y 0 := h 0
  have q : k (b x) * x 1 = k (b y) * y 1 := h 1
  have z : k (a x) * x 2 = k (a y) * y 2 := h 2
  rw [v] at p q
  rw [u] at z
  calc
    x = pt (x 0) (x 1) (x 2) 0 0 := (unpack3 px).symm
    _ = pt (y 0) (y 1) (y 2) 0 0 := by
      rw [mul_left_cancel₀ (range hy₂).ne' p,mul_left_cancel₀ (range hy₂).ne' q,
        mul_left_cancel₀ (range hy₁).ne' z]
    _ = y := unpack3 py

end Brunnian.Bing.BarMap
