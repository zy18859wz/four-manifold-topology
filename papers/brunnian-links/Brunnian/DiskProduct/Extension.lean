module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Subpath

/-!
# Preserving the circle coordinates of a path

Subdivide the parameter interval so that on each piece either the
prescribed function is continuous, or there are no prescribed points.
In the latter case join the endpoint values by any path. For a path
in a disk this allows us to keep every point already on its boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function unitInterval Topology

variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]

theorem bridge (f : I → Y) {a b : I} (h : a ≤ b) :
    ∃ g : I → Y, Continuous g ∧ g a = f a ∧ g b = f b := by
  rcases h.eq_or_lt with rfl|h
  · exact ⟨fun _ => f a,continuous_const,rfl,rfl⟩
  let p := PathConnectedSpace.somePath (f a) (f b)
  have d : b.val - a.val ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr h).ne'
  refine ⟨fun t => p.extend ((t.val-a.val)/(b.val-a.val)),?_,?_,?_⟩
  · exact p.continuous_extend.comp
      ((continuous_subtype_val.sub continuous_const).div_const _)
  · dsimp only
    rw [sub_self,zero_div,p.extend_zero]
  · dsimp only
    rw [div_self d,p.extend_one]

theorem extend_on_closed {s U : Set I} (cs : IsClosed s) (o : IsOpen U)
    (sub : s ⊆ U) {f : I → Y} (hf : ContinuousOn f U) :
    ∃ g : I → Y, Continuous g ∧ EqOn g f s := by
  classical
  let V : Bool → Set I := fun b => if b then U else sᶜ
  have ov : ∀ b, IsOpen (V b) := by
    rintro (_|_)
    · exact cs.isOpen_compl
    · exact o
  have cover : univ ⊆ ⋃ b, V b := by
    intro t _
    by_cases h : t ∈ s
    · exact mem_iUnion.mpr ⟨true,sub h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨t,h₀,inc,⟨N,hN⟩,part⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ov cover
  have step (k : ℕ) : ∃ g : I → Y, ContinuousOn g (Iic (t k)) ∧
      EqOn g f (Iic (t k) ∩ s) ∧ g (t k) = f (t k) := by
    induction k with
    | zero =>
      refine ⟨f,?_,fun _ _ => rfl,rfl⟩
      rw [h₀,show (0 : I) = ⊥ from rfl,Iic_bot]
      exact continuousOn_singleton f _
    | succ k ih =>
      obtain ⟨g,cg,eg,hg⟩ := ih
      have hk := inc (Nat.le_succ k)
      have seg : ∃ p : I → Y, ContinuousOn p (Icc (t k) (t (k+1))) ∧
          p (t k) = f (t k) ∧ p (t (k+1)) = f (t (k+1)) ∧
          EqOn p f (Icc (t k) (t (k+1)) ∩ s) := by
        obtain ⟨b,hb⟩ := part k
        cases b
        · obtain ⟨p,cp,hp,hq⟩ := bridge f hk
          exact ⟨p,cp.continuousOn,hp,hq,fun _ h => (hb h.1 h.2).elim⟩
        · exact ⟨f,hf.mono hb,rfl,rfl,fun _ _ => rfl⟩
      obtain ⟨p,cp,hp,hq,ep⟩ := seg
      let w : I → Y := fun x => if x ≤ t k then g x else p x
      have left : EqOn w g (Iic (t k)) := fun _ hx => ite_eq_left hx
      have right : EqOn w p (Icc (t k) (t (k+1))) := by
        intro x hx
        by_cases h : x ≤ t k
        · have e := le_antisymm h hx.1
          rw [left h,e,hg,hp]
        · exact ite_eq_right h
      refine ⟨w,?_,?_,(right ⟨hk,le_rfl⟩).trans hq⟩
      · rw [← Iic_union_Icc_eq_Iic hk]
        exact (cg.congr left).union_of_isClosed (cp.congr right) isClosed_Iic isClosed_Icc
      · rintro x ⟨hx,hs⟩
        rcases le_total x (t k) with h|h
        · exact (left h).trans (eg ⟨h,hs⟩)
        · exact (right ⟨h,hx⟩).trans (ep ⟨⟨h,hx⟩,hs⟩)
  obtain ⟨g,hg,eg,_⟩ := step N
  rw [hN N le_rfl,show (1 : I) = ⊤ from rfl,Iic_top] at hg eg
  exact ⟨g,continuousOn_univ.mp hg,fun _ h => eg ⟨trivial,h⟩⟩

def normalize (z : ℂ) : Circle := by
  classical
  by_cases h : z = 0
  · exact 1
  exact ⟨‖z‖⁻¹ • z,by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)⟩

theorem normalize_ne {z : ℂ} (h : z ≠ 0) :
    (normalize z : ℂ) = ‖z‖⁻¹ • z := by simp [normalize,h]

theorem circle_extension (f : I → ℂ) (hf : Continuous f) :
    ∃ g : C(I,Circle), ∀ t, ‖f t‖ = 1 → (g t : ℂ) = f t := by
  let U := {t | f t ≠ 0}
  have sub : {t | ‖f t‖ = 1} ⊆ U := by
    intro x hx h
    change ‖f x‖ = 1 at hx
    simp [h] at hx
  have g : ContinuousOn (normalize ∘ f) U := by
    refine IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    have e : ∀ x ∈ U, ‖f x‖ ≠ 0 := fun _ h => norm_ne_zero_iff.mpr h
    exact ((hf.norm.continuousOn.inv₀ e).smul hf.continuousOn).congr fun _ hx =>
      normalize_ne hx
  obtain ⟨q,cq,eq⟩ := extend_on_closed (isClosed_eq hf.norm continuous_const)
    (isOpen_ne_fun hf continuous_const) sub g
  refine ⟨⟨q,cq⟩,fun t ht => ?_⟩
  change (q t : ℂ) = _
  rw [eq ht,comp_apply,normalize_ne (sub ht),ht,inv_one,one_smul]

end Brunnian.DiskProduct
