module

public import Brunnian.Framing.Peripheral
public import Mathlib.GroupTheory.FreeGroup.Center

/-!
# The longitude correction

The torus twist fixes the meridian and adds an arbitrary integer
multiple of it to the longitude. After mapping to a free group where
the meridian goes to a specified letter, commutation forces the
longitude to go to a power of that same letter. The opposite twist
kills the longitude.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup Appendix Bouquet
open DiskProduct (fiber fix product_ext fiber_fst fiber_snd fixed_fst)

attribute [local implicit_reducible] DiskProduct.fix DiskProduct.fiber

def action (k : ℤ) :
    FundamentalGroup (S 1 × Circle) (start,1) →* FundamentalGroup (S 1 × Circle) (start,1) :=
  mapOfEq (twist k) (twist_fiber k 1)

def turned (k : ℤ) (p : Path (start,(1 : Circle)) (start,1)) :
    Path (start,(1 : Circle)) (start,1) :=
  (p.map (twist k).continuous).cast (twist_fiber k 1).symm (twist_fiber k 1).symm

theorem action_loop (k : ℤ) (p : Path (start,(1 : Circle)) (start,1)) :
    action k (loopClass p) = loopClass (turned k p) := by
  rw [action,mapOfEq_apply,turned,loopClass,loopClass,Path.Homotopic.Quotient.mk_cast]
  rfl

theorem action_normal (k : ℤ) : action k (normal start) = normal start := by
  let p := revolution.map (fiber start).continuous
  have e : turned k p = p := by
    apply Path.ext
    funext t
    exact twist_fiber k (revolution t)
  change action k (loopClass p) = loopClass p
  rw [action_loop,e]

def horizontal : Path (start,(1 : Circle)) (start,1) :=
  (revolution.map circleSphere.continuous).map (fix (1 : Circle)).continuous

@[simp] theorem horizontal_class : loopClass horizontal = longitude := rfl

theorem turn_longitude_fst (k : ℤ) :
    (turned k horizontal).map (continuous_fst (Y := Circle)) =
      revolution.map circleSphere.continuous := by
  apply Path.ext
  rfl

theorem turn_longitude_snd (k : ℤ) :
    (turned k horizontal).map continuous_snd = laps k := by
  apply Path.ext
  funext t
  change rot k (circleSphere (revolution t)) * 1 = Wedge.turn t ^ k
  simp [rot]

theorem action_longitude (k : ℤ) :
    action k longitude = longitude * normal start ^ k := by
  have e : action k longitude = loopClass (turned k horizontal) := action_loop k horizontal
  rw [e]
  apply product_ext
  · rw [map_mul,map_zpow,normal,fiber_fst,one_zpow,mul_one,longitude,fixed_fst]
    exact congrArg loopClass (turn_longitude_fst k)
  · rw [map_mul,map_zpow,longitude,fixed_snd,one_mul,normal,fiber_snd]
    exact (congrArg loopClass (turn_longitude_snd k)).trans (laps_class k)

theorem longitude_power {ι : Type}
    (χ : FundamentalGroup (S 1 × Circle) (start,1) →* FreeGroup ι)
    {i : ι} (h : χ (normal start) = FreeGroup.of i) :
    ∃ j : ℤ, (FreeGroup.of i) ^ j = χ longitude := by
  have a := longitude_commute.map χ
  rw [h] at a
  exact Subgroup.mem_zpowers_iff.mp (FreeGroup.commute_of_iff.mp a)

theorem adjust_longitude {ι : Type}
    (χ : FundamentalGroup (S 1 × Circle) (start,1) →* FreeGroup ι)
    {i : ι} (h : χ (normal start) = FreeGroup.of i) :
    ∃ k : ℤ, χ (action k (normal start)) = FreeGroup.of i ∧ χ (action k longitude) = 1 := by
  obtain ⟨j,hj⟩ := longitude_power χ h
  exact ⟨-j,by rw [action_normal,h],by
    rw [action_longitude,map_mul,map_zpow,h,← hj,zpow_neg,mul_inv_cancel]⟩

end Brunnian.Framing
