import EmbeddedSurfaces.Geometry.Targets
import Mathlib.Analysis.Normed.Module.Normalize

/-! Explicit positive-first-coordinate chart used to test the fundamental
class in the round-orientation predicate. -/
noncomputable section
open Set Topology NormedSpace
namespace EmbeddedSurfaces.Geometry.RoundOrientationChart
variable {n : ℕ}
private def vector (v : Fin n → ℝ) : Euclid (n+1) := WithLp.toLp 2 (Fin.cons 1 v)
@[simp] private theorem head (v : Fin n → ℝ) : vector v 0=1 := rfl
@[simp] private theorem tail (v : Fin n → ℝ) (i : Fin n) : vector v i.succ=v i := rfl
private theorem ne (v : Fin n → ℝ) : vector v≠0 := fun h => one_ne_zero
  (show (1:ℝ)=0 from congrArg (fun x : Euclid (n+1) => x 0) h)
private theorem vec_cont : Continuous (vector (n:=n)) := by
  unfold vector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j
private def embed (v : Fin n → ℝ) : StandardSphere n :=
  ⟨normalize (vector v),by simpa using norm_normalize (ne v)⟩
private theorem embed_cont : Continuous (embed (n:=n)) := by
  apply Continuous.subtype_mk
  exact (vec_cont.norm.inv₀ fun v => norm_ne_zero_iff.mpr (ne v)).smul vec_cont
private theorem positive (v : Fin n → ℝ) : 0 < (embed v).val 0 := by
  change 0< ‖vector v‖⁻¹ * 1
  simp [norm_pos_iff,ne]
private def hemisphere (n : ℕ) : Set (StandardSphere n) := {x | 0<x.val 0}
private theorem hemisphere_open (n) : IsOpen (hemisphere n) := by
  apply isOpen_lt continuous_const
  fun_prop
private def project (x : hemisphere n) (i : Fin n) := x.val.val i.succ/x.val.val 0
private theorem inverse (x : hemisphere n) : embed (project x)=x.val := by
  have h : 0<x.val.val 0 := x.property
  have e : vector (project x)=(x.val.val 0)⁻¹ • x.val.val := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (inv_mul_cancel₀ h.ne').symm
    · exact div_eq_inv_mul (x.val.val j.succ) (x.val.val 0)
  apply Subtype.ext
  change normalize (vector _)=_
  rw [e,normalize_smul_of_pos (inv_pos.mpr h),normalize_eq_self_of_norm_eq_one]
  simpa using x.val.property

def coordinates (n : ℕ) : (Fin n → ℝ) ≃ₜ hemisphere n where
  toFun v := ⟨embed v,positive v⟩
  invFun := project
  left_inv v := by
    funext i
    change (‖vector v‖⁻¹ * v i)/(‖vector v‖⁻¹ * 1)=v i
    field_simp [norm_ne_zero_iff.mpr (ne v)]
  right_inv x := Subtype.ext (inverse x)
  continuous_toFun := embed_cont.subtype_mk _
  continuous_invFun := by
    apply continuous_pi; intro i
    unfold project
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => x.property.ne')

def chart (n : ℕ) : C(Fin n → ℝ,StandardSphere n) := ⟨embed,embed_cont⟩
theorem chart_embedding (n : ℕ) : IsOpenEmbedding (chart n) :=
  (hemisphere_open n).isOpenEmbedding_subtypeVal.comp (coordinates n).isOpenEmbedding

theorem chart_formula (v : Fin n → ℝ) :
    0 < (chart n v).val 0 ∧ ∀ i : Fin n, (chart n v).val i.succ=(chart n v).val 0 * v i :=
  ⟨positive v,fun i => by change ‖vector v‖⁻¹ * v i = (‖vector v‖⁻¹ * 1) * v i; rw [mul_one]⟩

theorem chart_unique (u : C(Fin n → ℝ,StandardSphere n))
    (formula : ∀ v, 0 < (u v).val 0 ∧ ∀ i : Fin n, (u v).val i.succ=(u v).val 0*v i) :
    u=chart n := by
  apply ContinuousMap.ext
  intro v
  let x : hemisphere n := ⟨u v,(formula v).1⟩
  have e : project x=v := by
    funext i
    change (u v).val i.succ/(u v).val 0=v i
    rw [(formula v).2 i,mul_div_cancel_left₀ _ (formula v).1.ne']
  exact (inverse x).symm.trans (congrArg embed e)

/-- The fixed chart is the unique chart in the round-orientation test.
Its remaining condition is the local singular-chain orientation equation. -/
theorem round_iff (o : Orientation n (StandardSphere n)) :
    IsRoundOrientation o ↔ PositiveChart o (chart n) := by
  constructor
  · rintro ⟨u,h,f⟩
    exact chart_unique u f ▸ h
  · exact fun h => ⟨chart n,h,chart_formula⟩

end EmbeddedSurfaces.Geometry.RoundOrientationChart
#print axioms EmbeddedSurfaces.Geometry.RoundOrientationChart.chart_embedding
#print axioms EmbeddedSurfaces.Geometry.RoundOrientationChart.chart_formula

#print axioms EmbeddedSurfaces.Geometry.RoundOrientationChart.round_iff
