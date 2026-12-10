import EmbeddedSurfaces.Geometry.SeedSmoothLevel
import EmbeddedSurfaces.Geometry.SeedPageWall
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact smooth regular level separates the two actual horizontal pages
and meets every fiber of every marked vertical annulus. -/
noncomputable section
open Set Function Topology Filter
open scoped ContDiff Manifold
set_option maxHeartbeats 800000
attribute [local irreducible] EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel

private theorem smooth_approx {g : ℕ} (u : C(surface g,ℝ)) {ε : ℝ} (he : 0<ε) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : surface g, dist (f x.val) (u x)<ε := by
  let B (x : Space) : Set ℝ := ⋂ hx : x ∈ surface g, Metric.ball (u ⟨x,hx⟩) ε
  have convex (x : Space) : Convex ℝ (B x) := convex_iInter (fun _ => convex_ball ..)
  have localData (x : Space) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ B y := by
    by_cases hx : x ∈ surface g
    · let q : surface g := ⟨x,hx⟩
      let V := u ⁻¹' Metric.ball (u q) ε
      have ho : IsOpen V := Metric.isOpen_ball.preimage u.continuous
      obtain ⟨W,hW,hV⟩ := isOpen_induced_iff.mp ho
      have qV : q∈V := (show u q ∈ Metric.ball (u q) ε from Metric.mem_ball_self he)
      have xW : x∈W := (show q∈Subtype.val ⁻¹' W from hV.symm ▸ qV)
      refine ⟨u q,?_⟩
      filter_upwards [hW.mem_nhds xW] with y hy
      apply mem_iInter.mpr
      intro hs
      have hh : (⟨y,hs⟩ : surface g) ∈ V := hV ▸ hy
      change dist (u q) (u ⟨y,hs⟩)<ε
      rw [dist_comm]; exact hh
    · refine ⟨0,?_⟩
      filter_upwards [(surface_compact g).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact mem_iInter.mpr (fun h => (hy h).elim)
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n:=⊤) 𝓘(ℝ,Space) convex localData
  exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,fun x => mem_iInter.mp (hf x.val) x.property⟩

/-- Uniform approximation of arbitrary data on the original surface by the
restriction of a smooth ambient function transverse there at level zero. -/
theorem approximate {g : ℕ} (u : C(surface g,ℝ)) {ε : ℝ} (he : 0<ε) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ Regular g f ∧ ∀ x : surface g, dist (f x.val) (u x)<ε := by
  obtain ⟨f,hf,close⟩ := smooth_approx u (half_pos he)
  obtain ⟨R,bound⟩ := (surface_compact g).isBounded.exists_norm_le
  let B:=max R 1
  have hB : 0<B := zero_lt_one.trans_le (le_max_right ..)
  have hD : 0<B+1 := by positivity
  let δ:=(ε/2)/(B+1)
  have hd : 0<δ := div_pos (half_pos he) hD
  obtain ⟨a,hr,ha⟩ := (dense_regular g hf).exists_mem_open (Metric.isOpen_ball (x:=(0:Parameter)) (ε:=δ))
    ⟨0,Metric.mem_ball_self hd⟩
  have hnorm : ‖a‖<δ := mem_ball_zero_iff.mp ha
  refine ⟨perturb f a,perturb_smooth hf a,hr,fun x => ?_⟩
  have hx : ‖x.val‖≤B := (bound _ x.property).trans (le_max_left ..)
  have lin : ‖a.1 x.val‖ ≤ ‖a‖*B :=
    (a.1.le_opNorm _).trans (mul_le_mul (le_max_left ..) hx (norm_nonneg _) (norm_nonneg a))
  have bias : ‖a.2‖≤‖a‖ := le_max_right .. 
  have err : dist (perturb f a x.val) (f x.val)<ε/2 := by
    rw [Real.dist_eq]
    have eqn : perturb f a x.val-f x.val=a.1 x.val-a.2 := by unfold perturb; ring
    rw [eqn]
    calc |a.1 x.val-a.2| ≤ ‖a.1 x.val‖ + ‖a.2‖ := by simpa only [Real.norm_eq_abs] using norm_sub_le (a.1 x.val) a.2 
         _ ≤ ‖a‖*B+‖a‖ := add_le_add lin bias
         _ = ‖a‖*(B+1) := by ring
         _ < ε/2 := (lt_div_iff₀ hD).mp hnorm
  exact (dist_triangle _ (f x.val) _).trans_lt ((add_lt_add err (close x)).trans_eq (add_halves ε))

open PageBoundary ProductMarking
/-- The centered interval coordinate in the verified marked product. -/
def markedHeight (g : ℕ) : C(surface g,ℝ) :=
  ⟨fun x => ((surfaceEquiv g x).val.2:ℝ)-1/2,by fun_prop⟩

def fiber {g : ℕ} (z : perimeter g) : C(unitInterval,surface g) :=
  ((surfaceEquiv g).symm : C(wall g,surface g)).comp
    ⟨fun t => ⟨(z.val,t),Or.inr z.property⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

theorem fiber_height {g : ℕ} (z : perimeter g) (t : unitInterval) :
    markedHeight g (fiber z t)=t.val-1/2 := by
  change (((surfaceEquiv g) ((surfaceEquiv g).symm _)).val.2:ℝ)-1/2=_
  rw [Homeomorph.apply_symm_apply]; rfl

/-- The approximation can be made in an arbitrarily thin middle strip.
Consequently every transverse interval meets the regular level and the two
horizontal pages have opposite strict signs. -/
theorem separator (g : ℕ) {ε : ℝ} (hε : 0<ε) (thin : ε<1/2) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ Regular g f ∧
      IsCompact (surface g ∩ f ⁻¹' {0}) ∧
      (∀ x : surface g, dist (f x.val) (markedHeight g x)<ε) ∧
      (∀ x : surface g, f x.val=0 → |markedHeight g x|<ε ∧ (surfaceEquiv g x).val.1∈perimeter g) ∧
      (∀ x : surface g, (surfaceEquiv g x).val.2=0 → f x.val<0) ∧
      (∀ x : surface g, (surfaceEquiv g x).val.2=1 → 0<f x.val) ∧
      ∀ z : perimeter g, ∃ t : unitInterval, f (fiber z t).val=0 := by
  obtain ⟨f,hf,reg,near⟩:=approximate (markedHeight g) hε
  have neg (x : surface g) (hx : (surfaceEquiv g x).val.2=0) : f x.val<0 := by
    have a:=near x
    change |f x.val-(((surfaceEquiv g x).val.2:ℝ)-1/2)|<ε at a
    rw [hx,abs_lt] at a
    change _ ∧ f x.val-((0:ℝ)-1/2)<ε at a; linarith
  have pos (x : surface g) (hx : (surfaceEquiv g x).val.2=1) : 0<f x.val := by
    have a:=near x
    change |f x.val-(((surfaceEquiv g x).val.2:ℝ)-1/2)|<ε at a
    rw [hx,abs_lt] at a
    change -ε<f x.val-((1:ℝ)-1/2) ∧ _ at a; linarith
  refine ⟨f,hf,reg,(surface_compact g).inter_right (isClosed_singleton.preimage hf.continuous),near,?_,neg,pos,?_⟩
  · intro x hx
    have h:=near x
    refine ⟨by simpa [hx,Real.dist_eq] using h,?_⟩
    exact (surfaceEquiv g x).property.resolve_left (fun w => w.elim (fun t => (neg x t).ne hx) (fun t => (pos x t).ne' hx))
  · intro z
    let G:=fun t => f (fiber z t).val
    have smoothPath : Continuous G := hf.continuous.comp (continuous_subtype_val.comp (fiber z).continuous)
    have h (t : unitInterval) : (surfaceEquiv g (fiber z t)).val.2=t :=
      congrArg (fun v : wall g => v.val.2) ((surfaceEquiv g).apply_symm_apply _)
    exact intermediate_value_univ (0:unitInterval) 1 smoothPath ⟨(neg _ (h 0)).le,(pos _ (h 1)).le⟩

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.approximate
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.separator
