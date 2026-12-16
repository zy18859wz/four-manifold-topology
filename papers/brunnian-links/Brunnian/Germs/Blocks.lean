module

public import Brunnian.Germs.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Orientation signs in adapted coordinates

Use the two real coordinate planes in normal, tangent order.
For each positive two-by-two matrix a choice of a quarter turn
makes the whole segment from the quarter turn to the matrix
nonsingular. The segment to the identity works for either choice.
The lower left block can be arbitrary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function
open ContinuousLinearMap

abbrev Axis := ℝ × ℝ
abbrev Space := Axis × Axis
abbrev Block := Axis →L[ℝ] Axis
abbrev Op := Space →L[ℝ] Space

/-- The two columns are the images of the ordered coordinate vectors. -/
def determinant (A : Block) : ℝ :=
  (A (1,0)).1 * (A (0,1)).2 - (A (0,1)).1 * (A (1,0)).2

theorem regular {A : Block} (h : 0 < determinant A) : Injective A := by
  apply injective_of_zero
  rintro ⟨x,y⟩ e
  have v : x • A (1,0) + y • A (0,1) = (0 : Axis) := by
    rw [← map_smul,← map_smul,← map_add]
    simpa [Prod.smul_mk] using e
  have h₁ : x * (A (1,0)).1 + y * (A (0,1)).1 = 0 := congrArg Prod.fst v
  have h₂ : x * (A (1,0)).2 + y * (A (0,1)).2 = 0 := congrArg Prod.snd v
  have hx : determinant A * x = 0 := by
    unfold determinant
    linear_combination (A (0,1)).2 * h₁ - (A (0,1)).1 * h₂
  have hy : determinant A * y = 0 := by
    unfold determinant
    linear_combination (A (1,0)).1 * h₂ - (A (1,0)).2 * h₁
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left h.ne')
    ((mul_eq_zero.mp hy).resolve_left h.ne')

def rotate (ε : ℝ) : Block :=
  ε • ((-snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ))

theorem positive_segment {A : Block} {ε : ℝ} (h : 0 < determinant A)
    (he : ε ^ 2 = 1) (hm : 0 ≤ ε * ((A (1,0)).2 - (A (0,1)).1))
    (t : ℝ) (ht : t ∈ Times) :
    0 < determinant ((1-t) • rotate ε + t • A) := by
  have eq : determinant ((1-t) • rotate ε + t • A) =
      (1-t)^2 * ε^2 + (1-t) * t * (ε * ((A (1,0)).2 - (A (0,1)).1)) +
      t^2 * determinant A := by
    simp [determinant, rotate]
    ring
  rw [eq,he,mul_one]
  have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) hm
  rcases eq_or_ne t 0 with e|e
  · subst t
    norm_num
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) m)
      (mul_pos (sq_pos_of_ne_zero e) h)

theorem quarter {A : Block} (h : 0 < determinant A) :
    ∃ ε : ℝ, (∀ t ∈ Times, 0 < determinant ((1-t) • rotate ε + t • ContinuousLinearMap.id ℝ Axis)) ∧
      ∀ t ∈ Times, 0 < determinant ((1-t) • rotate ε + t • A) := by
  obtain ⟨ε,he,hm⟩ : ∃ ε : ℝ, ε^2 = 1 ∧ 0 ≤ ε * ((A (1,0)).2 - (A (0,1)).1) := by
    rcases le_total 0 ((A (1,0)).2 - (A (0,1)).1) with p|p
    · exact ⟨1,one_pow _,by simpa using p⟩
    · exact ⟨-1,by norm_num,by simpa using p⟩
  refine ⟨ε,positive_segment ?_ he ?_,positive_segment h he hm⟩
  · norm_num [determinant]
  · simp

def normal (L : Op) : Block := (fst ℝ Axis Axis).comp (L.comp (inl ℝ Axis Axis))

def tangent (L : Op) : Block := (snd ℝ Axis Axis).comp (L.comp (inr ℝ Axis Axis))

structure Positive (L : Op) : Prop where
  plane : ∀ v, (L (0,v)).1 = 0
  normal_pos : 0 < determinant (normal L)
  tangent_pos : 0 < determinant (tangent L)

theorem id_positive : Positive (ContinuousLinearMap.id ℝ Space) :=
  ⟨fun _ => rfl,by norm_num [determinant,normal],by norm_num [determinant,tangent]⟩

theorem Positive.ker_normal {L : Op} (p : Positive L) {x : Space}
    (h : (L x).1 = 0) : x.1 = 0 := by
  apply regular p.normal_pos
  rw [map_zero]
  change (L (x.1,0)).1 = 0
  have e : (x.1,(0 : Axis)) = x - ((0 : Axis),x.2) := by ext <;> simp
  rw [e,map_sub,Prod.fst_sub,p.plane,h,sub_zero]

theorem Positive.injective {L : Op} (p : Positive L) : Injective L := by
  apply injective_of_zero
  rintro ⟨u,v⟩ e
  have a : u = 0 := p.ker_normal (congrArg Prod.fst e)
  subst u
  refine Prod.ext rfl (regular p.tangent_pos ?_)
  change tangent L v = tangent L 0
  rw [map_zero]
  exact congrArg Prod.snd e

theorem Positive.injective_normal {L : Op} (p : Positive L) :
    Injective (((fst ℝ Axis Axis).comp L).prod (snd ℝ Axis Axis)) := by
  apply injective_of_zero
  intro x h
  have e : x.2 = 0 := congrArg Prod.snd h
  exact Prod.ext (p.ker_normal (congrArg Prod.fst h)) e

theorem Positive.segments {L : Op} (p : Positive L) :
    ∃ R : Op, (∀ v, (R (0,v)).1 = 0) ∧
      (∀ t ∈ Times, Positive ((1-t) • R + t • ContinuousLinearMap.id ℝ Space)) ∧
      ∀ t ∈ Times, Positive ((1-t) • R + t • L) := by
  obtain ⟨a,e,f⟩ := quarter p.normal_pos
  obtain ⟨b,g,h⟩ := quarter p.tangent_pos
  let R := (rotate a).prodMap (rotate b)
  have m (v : Axis) : (R (0,v)).1 = 0 := map_zero (rotate a)
  refine ⟨R,m,fun t ht => ⟨?_,e t ht,g t ht⟩,fun t ht => ⟨?_,f t ht,h t ht⟩⟩
  · intro v
    simp [m]
  · intro v
    simp [m,p.plane]

end Brunnian.Germs
