module

public import Brunnian.Pinch.Model
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Degree and the chosen boundary turn

The interval map used to parameterize every circle of the rose has
degree one. Its pointwise integer powers represent exactly the same
integer powers of its class under path concatenation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function CategoryTheory FundamentalGroup Bouquet Appendix unitInterval

theorem homeo_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Bijective (mapOfEq ⟨e,e.continuous⟩ h) := by
  subst y
  have eq : mapOfEq ⟨e,e.continuous⟩ (rfl : e x = e x) = (induced e x).toMonoidHom := by
    ext1 p
    rw [mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [eq]
  exact (induced e x).bijective

def laps (k : ℤ) : Path (1 : Circle) 1 :=
  ⟨⟨fun t => Wedge.turn t ^ k,by fun_prop⟩,by simp,by simp⟩

@[simp] theorem laps_apply (k : ℤ) (t : I) : laps k t = Wedge.turn t ^ k := rfl

def revolution : Path (1 : Circle) 1 :=
  ⟨Wedge.turn,Wedge.turn_zero,Wedge.turn_one⟩

@[simp] theorem revolution_apply (t : I) : revolution t = Wedge.turn t := rfl

theorem all_laps :
    ∃ e : Multiplicative ℤ ≃* FundamentalGroup Circle 1, ∀ k : ℤ,
      e (Multiplicative.ofAdd k) = loopClass (laps k) := by
  let _ : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let u := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have h : u ((0:ℝ) : AddCircle (1:ℝ)) = 1 := Wedge.turn_zero
  let f : C(AddCircle (1:ℝ),Circle) := ⟨u,u.continuous⟩
  let e := MulEquiv.ofBijective (mapOfEq f h) (homeo_bijective u h)
  let χ := AddCircle.windingNumberIso ((0:ℝ) : AddCircle (1:ℝ))
  refine ⟨χ.symm.trans e,fun k => ?_⟩
  let p := AddCircle.zsmulLoop 1 0 k
  have q : χ (loopClass p) = Multiplicative.ofAdd k := AddCircle.windingNumber_zsmulLoop 0 k
  rw [MulEquiv.trans_apply,← q,χ.symm_apply_apply]
  change (mapOfEq f h) (loopClass p) = _
  rw [mapOfEq_apply]
  apply End.ext
  change (Path.Homotopic.Quotient.mk (p.map f.continuous)).cast h.symm h.symm =
    Path.Homotopic.Quotient.mk (laps k)
  rw [← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext; funext t
  change u (AddCircle.zsmulLoop 1 0 k t) = Wedge.turn t ^ k
  rw [AddCircle.zsmulLoop_apply,AddCircle.coe_zero,add_zero,mul_one,
    AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul,
    ← AddCircle.homeomorphCircle_apply (one_ne_zero : (1:ℝ) ≠ 0)]
  rfl

def turning : FundamentalGroup Circle 1 := loopClass revolution

theorem turning_iso : ∃ e : Multiplicative ℤ ≃* FundamentalGroup Circle 1,
    e (Multiplicative.ofAdd 1) = turning := by
  obtain ⟨e,he⟩ := all_laps
  have a : laps 1 = revolution := by apply Path.ext; funext t; simp
  exact ⟨e,(he 1).trans (congrArg loopClass a)⟩

theorem laps_class (k : ℤ) : loopClass (laps k) = turning ^ k := by
  obtain ⟨e,he⟩ := all_laps
  have a : laps 1 = revolution := by apply Path.ext; funext t; simp
  have h : e (Multiplicative.ofAdd 1) = turning := (he 1).trans (congrArg loopClass a)
  rw [← h,← map_zpow,← ofAdd_zsmul,zsmul_eq_mul,mul_one,he]
  simp

theorem turn_generates (v : FundamentalGroup Circle 1) : ∃ k : ℤ, turning ^ k = v := by
  obtain ⟨e,h⟩ := turning_iso
  refine ⟨(e.symm v).toAdd,?_⟩
  rw [← h,← map_zpow]
  simp [← ofAdd_zsmul]

end Brunnian.Framing
