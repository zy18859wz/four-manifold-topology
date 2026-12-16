module

public import Brunnian.Bouquet.Graph

/-!
# The coordinate circle wedge as a graph

Each attached interval traverses one coordinate circle once. Its two
endpoints map to the common point and no other identifications occur.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.Wedge
open Set Function unitInterval Topology

def turn : C(I,Circle) :=
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  ⟨fun t => e (t.val : AddCircle (1:ℝ)),
    e.continuous.comp ((AddCircle.continuous_mk' _).comp continuous_subtype_val)⟩

@[simp] theorem turn_zero : turn 0 = 1 := by
  change AddCircle.homeomorphCircle one_ne_zero ((0:ℝ) : AddCircle (1:ℝ)) = _
  rw [AddCircle.coe_zero,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]

@[simp] theorem turn_one : turn 1 = 1 := by
  change AddCircle.homeomorphCircle one_ne_zero ((1:ℝ) : AddCircle (1:ℝ)) = _
  rw [AddCircle.coe_period,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]

theorem turn_inj {s t : I} (a : s ≠ 1) (b : t ≠ 1) (e : turn s = turn t) : s = t := by
  have h (u : I) (n : u ≠ 1) : u.val ∈ Ico (0:ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨u.property.1,lt_of_le_of_ne u.property.2 (fun p => n (Subtype.ext p))⟩
  have k := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).injective e
  exact Subtype.ext (AddCircle.injOn_coe_Ico (1:ℝ) 0 (h s a) (h t b) k)

theorem turn_ne {s : I} (a : s ≠ 0) (b : s ≠ 1) : turn s ≠ 1 :=
  fun e => a (turn_inj b zero_ne_one (e.trans turn_zero.symm))

theorem turn_surj : Surjective turn := by
  intro c
  obtain ⟨q,rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective c
  let _ : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨t,h,rfl⟩ := AddCircle.eq_coe_Ico q
  exact ⟨⟨t,h.1,h.2.le⟩,rfl⟩

variable {X : Type} [TopologicalSpace X] (x : X) (ι : Type)

def graph : Graph ι X (Wedge x ι) where
  incl := base x ι
  inj := base_injective x ι
  arc i := (loop x i).comp turn
  src _ := x
  dst _ := x
  lo i := by simp
  hi i := by simp
  away i t a b := by
    rintro ⟨y,e⟩
    exact turn_ne a b ((loop_self x i _).symm.trans
      (congrArg (fun z : Wedge x ι => z.val.2 i) e.symm))
  unique i j s t a b _ d e := by
    have h : i = j := by
      by_contra n
      have v := congrArg (fun z : Wedge x ι => z.val.2 i) e
      exact turn_ne a b ((loop_self x i _).symm.trans (v.trans (loop_other x n _)))
    subst j
    exact ⟨rfl,turn_inj b d (loop_injective x i e)⟩
  cover z := by
    rcases cover x z with h|⟨i,c,e⟩
    · exact Or.inl h
    obtain ⟨s,rfl⟩ := turn_surj c
    exact Or.inr ⟨i,s,e⟩

end Brunnian.Bouquet.Wedge
