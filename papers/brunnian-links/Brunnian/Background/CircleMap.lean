module

public import Brunnian.Bing.Angle
public import Brunnian.Background.Isotopy

/-!
# The coordinate circle as the quotient of the unit interval

A loop defines a continuous map on the coordinate circle. A continuous
family of loops does the same, even when the base point moves.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CircleMap
open Function Set Topology unitInterval Bing Real

abbrev S := ↥(sphere 1)
def start : S := polar ((0 : ℝ) : AddCircle period)

def tour : Path start start :=
  (AddCircle.zsmulLoop period 0 (-1)).map polar.continuous

theorem tour_eq (t : I) :
    tour t = polar (-((t.val * period : ℝ) : AddCircle period)) := by
  change polar (AddCircle.zsmulLoop period 0 (-1) t) = _
  rw [AddCircle.zsmulLoop_apply,neg_one_zsmul,AddCircle.coe_zero,add_zero]

theorem period_pos : 0 < period := mul_pos (by norm_num) pi_pos

theorem tour_surj : Surjective tour := by
  let _ : Fact (0 < period) := ⟨period_pos⟩
  intro z
  obtain ⟨x,hx,h⟩ := (AddCircle.coe_image_Icc_eq period 0).ge
    (mem_univ (-polar.symm z))
  rw [zero_add] at hx
  refine ⟨⟨x/period,div_nonneg hx.1 period_pos.le,
    (div_le_one period_pos).mpr hx.2⟩,?_⟩
  rw [tour_eq]
  change polar (-(((x/period)*period : ℝ) : AddCircle period)) = z
  change (x : AddCircle period) = -polar.symm z at h
  rw [div_mul_cancel₀ _ period_pos.ne',h,neg_neg,polar.apply_symm_apply]

theorem tour_inj {s t : I} (hs : s ≠ 1) (ht : t ≠ 1) (e : tour s = tour t) : s = t := by
  let _ : Fact (0 < period) := ⟨period_pos⟩
  have h {u : I} (hu : u ≠ 1) : u.val * period ∈ Ico 0 (0 + period) := by
    rw [zero_add]
    have a : u.val < 1 := lt_of_le_of_ne u.property.2 (fun h' => hu (Subtype.ext h'))
    exact ⟨mul_nonneg u.property.1 period_pos.le,mul_lt_of_lt_one_left period_pos a⟩
  rw [tour_eq,tour_eq] at e
  exact Subtype.ext (mul_right_cancel₀ period_pos.ne'
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (h hs) (h ht)).mp (neg_injective (polar.injective e))))

variable {Y : Type} [TopologicalSpace Y]

omit [TopologicalSpace Y] in
theorem descends {p : I → Y} (hp : p 0 = p 1) : FactorsThrough p tour := by
  have h : tour 0 = tour 1 := tour.source.trans tour.target.symm
  intro s t e
  by_cases hs : s = 1
  · subst s
    by_cases ht : t = 1
    · rw [ht]
    · rw [← tour_inj zero_ne_one ht (h.trans e),hp]
  by_cases ht : t = 1
  · subst t
    rw [tour_inj hs zero_ne_one (e.trans h.symm),hp]
  rw [tour_inj hs ht e]

theorem lift (p : C(I,Y)) (hp : p 0 = p 1) : ∃ f : C(S,Y), ∀ t, f (tour t) = p t := by
  have q : IsQuotientMap ⇑tour.toContinuousMap :=
    IsQuotientMap.of_surjective_continuous tour_surj tour.continuous
  exact ⟨q.lift p (descends hp),fun t => DFunLike.congr_fun (q.lift_comp p (descends hp)) t⟩

def ofLoop {y : Y} (p : Path y y) : C(S,Y) :=
  (lift p.toContinuousMap (p.source.trans p.target.symm)).choose

@[simp] theorem ofLoop_apply {y : Y} (p : Path y y) (t : I) : ofLoop p (tour t) = p t :=
  (lift p.toContinuousMap (p.source.trans p.target.symm)).choose_spec t

@[simp] theorem ofLoop_start {y : Y} (p : Path y y) : ofLoop p start = y := by
  exact (congrArg (ofLoop p) tour.source.symm).trans ((ofLoop_apply p 0).trans p.source)

@[simp] theorem ofLoop_tour (f : C(S,Y)) : ofLoop (tour.map f.continuous) = f := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := tour_surj z
  exact ofLoop_apply _ _

theorem family {a : I → Y} (p : ∀ t, Path (a t) (a t)) (h : Continuous ↿p) :
    (ofLoop (p 0)).Homotopic (ofLoop (p 1)) := by
  let b : C(I × I,Y) := ⟨(↿p) ∘ Prod.swap,h.comp continuous_swap⟩
  have e : b.curry 0 = b.curry 1 :=
    ContinuousMap.ext fun t => (p t).source.trans (p t).target.symm
  obtain ⟨g,hg⟩ := lift b.curry e
  refine ⟨⟨⟨fun z => g z.2 z.1,by fun_prop⟩,?_,?_⟩⟩
  · intro z
    obtain ⟨t,rfl⟩ := tour_surj z
    exact (DFunLike.congr_fun (hg t) 0).trans (ofLoop_apply _ _).symm
  · intro z
    obtain ⟨t,rfl⟩ := tour_surj z
    exact (DFunLike.congr_fun (hg t) 1).trans (ofLoop_apply _ _).symm

end Brunnian.CircleMap
