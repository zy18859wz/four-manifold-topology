import EmbeddedSurfaces.Geometry.SeedFaceGluing

/-! An explicit sweep across each of the g hole intervals and the g+1 gaps.
Each rectangle stays on one boundary gluing regime along its lower edge. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.Faces
variable {g : ℕ}

def along (x y : Axis g) : C(unitInterval,Axis g) where
  toFun u := ⟨(1-u.val)*x.val+u.val*y.val,by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr x.property.1),
        mul_nonneg u.property.1 (sub_nonneg.mpr y.property.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr x.property.2),
        mul_nonneg u.property.1 (sub_nonneg.mpr y.property.2)]⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

@[simp] theorem along_zero (x y : Axis g) : along x y 0 = x := Subtype.ext (by simp [along])
@[simp] theorem along_one (x y : Axis g) : along x y 1 = y := Subtype.ext (by simp [along])

theorem within {x y : Axis g} (h : x ≤ y) (u : unitInterval) :
    x.val ≤ (along x y u).val ∧ (along x y u).val ≤ y.val := by
  change x.val≤y.val at h
  change x.val ≤ (1-u.val)*x.val+u.val*y.val ∧ (1-u.val)*x.val+u.val*y.val ≤ y.val
  constructor <;> nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h)]

/-- A gap permits switching the y sign; a hole strip permits switching the z sign. -/
inductive Strips (g : ℕ) : Axis g → Axis g → Type where
  | start (x : Axis g) : Strips g x x
  | appendGap {a x : Axis g} (prev : Strips g a x) (y : Axis g) (lt : x < y)
      (gap : ∀ u, ¬openHole (g := g) (along x y u).val) : Strips g a y
  | appendHole {a x : Axis g} (prev : Strips g a x) (y : Axis g) (lt : x < y)
      (hole : ∀ u, closedHole (g := g) (along x y u).val) : Strips g a y

def leftTip (g : ℕ) : Axis g := ⟨-radius g,le_rfl,by linarith [radius_pos g]⟩
def rightTip (g : ℕ) : Axis g := ⟨radius g,by linarith [radius_pos g],le_rfl⟩

private def startHole (i : Fin g) : Axis g :=
  ⟨center i-1,by 
    have h : 0 ≤ (i.val:ℝ) := by positivity
    unfold center
    linarith [radius_pos g],
    by linarith [center_margin i]⟩

private def sweepEnd (g n : ℕ) (hn : n ≤ g) : Axis g :=
  if n=0 then leftTip g else
    ⟨3*(n:ℝ)+1,by 
      have h : 0 ≤ (n:ℝ) := by positivity
      linarith [radius_pos g],
      by 
        have e : (n:ℝ) ≤ g := by exact_mod_cast hn
        unfold radius
        linarith⟩

private theorem sweep_succ {n : ℕ} (h : n+1≤g) :
    (sweepEnd g (n+1) h).val = center (⟨n,h⟩ : Fin g)+1 := by
  simp [sweepEnd,center]

private theorem gap_before (i : Fin g) : (sweepEnd g i.val i.isLt.le).val < (startHole i).val := by
  by_cases h : i.val=0
  · simp [sweepEnd,h,startHole,leftTip,center]
    linarith [radius_pos g]
  · simp [sweepEnd,h,startHole,center]; ring_nf; norm_num

private theorem old_before {n : ℕ} {j : Fin g} (hj : j.val < n) (hn : n ≤ g) :
    center j+1 ≤ (sweepEnd g n hn).val := by
  have h : n ≠ 0 := by omega
  have e : (j.val:ℝ)+1 ≤ n := by exact_mod_cast hj
  simp [sweepEnd,h,center]
  linarith

private theorem new_after (i j : Fin g) (hj : i.val ≤ j.val) : (startHole i).val ≤ center j-1 := by
  have h : (i.val:ℝ) ≤ j.val := by exact_mod_cast hj
  change 3*((i.val:ℝ)+1)-1 ≤ 3*((j.val:ℝ)+1)-1
  linarith

private def build : (n : ℕ) → (h : n ≤ g) → Strips g (leftTip g) (sweepEnd g n h)
  | 0,_ => .start _
  | n+1,hn => by
    let i : Fin g := ⟨n,hn⟩
    let prev := build n (Nat.le_of_succ_le hn)
    have h₁ := gap_before i
    let first := Strips.appendGap prev (startHole i) h₁ (by
      intro u
      rcases within h₁.le u with ⟨lo,hi⟩
      rintro ⟨j,hj⟩
      rw [abs_lt] at hj
      rcases lt_or_ge j.val n with before | after
      · have w := old_before before (Nat.le_of_succ_le hn)
        linarith
      · have w := new_after i j after
        linarith)
    have stop := sweep_succ hn
    have h₂ : startHole i < sweepEnd g (n+1) hn := by
      change center i-1 < (sweepEnd g (n+1) hn).val
      rw [stop]; dsimp [i]; linarith
    exact Strips.appendHole first _ h₂ (fun u => by
      obtain ⟨lo,hi⟩ := within h₂.le u
      refine ⟨i,abs_le.mpr ⟨?_,?_⟩⟩
      · change center i-1 ≤ _ at lo; linarith
      · rw [stop] at hi; change _ ≤ center i+1 at hi; linarith)

/-- The interval preceding the rightmost cap starts after the last hole,
or at the left tip in genus zero. -/
def lastCut (g : ℕ) : Axis g := sweepEnd g g le_rfl

def beforeLast (g : ℕ) : Strips g (leftTip g) (lastCut g) := build g le_rfl

theorem lastCut_lt (g : ℕ) : lastCut g < rightTip g := by
    change sweepEnd g g le_rfl < rightTip g
    by_cases e : g=0
    · subst g; change -(radius 0)<radius 0; linarith [radius_pos 0]
    · change (sweepEnd g g _).val < radius g
      simp [sweepEnd,e,radius]; ring_nf; norm_num

def fullSweep (g : ℕ) : Strips g (leftTip g) (rightTip g) :=
  Strips.appendGap (beforeLast g) (rightTip g) (lastCut_lt g) (fun u => by
    rintro ⟨j,hj⟩
    have lo := (within (lastCut_lt g).le u).1
    change (sweepEnd g g le_rfl).val ≤ _ at lo
    have w := old_before j.isLt (le_rfl : g≤g)
    rw [abs_lt] at hj
    linarith)

end EmbeddedSurfaces.Geometry.Seed.Faces
