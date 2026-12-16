module

public import Brunnian.Bing.BarMap

/-!
# The cylinder map on the end disks

The homeomorphism is a smooth embedding on either end disk. This allows
the parametrized disk theorem to be applied on the two-sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.BarMap
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

theorem onto : SurjOn bend bar (disk 3) := by
  intro x hx
  have h : a x + b x ≤ 1 := by
    change x 0^2 + x 1^2 + x 2^2 ≤ 1
    rw [← sq3]
    exact hx.2
  obtain ⟨r,hr,t,ht,u,v⟩ := solve (by unfold a; positivity) (by unfold b; positivity) h
  have ku := (range ht.2).ne'
  have kv := (range hr.2).ne'
  let z := pt (x 0 / k t) (x 1 / k t) (x 2 / k r) 0 0
  have er : a z = r := by
    change (x 0 / k t)^2 + (x 1 / k t)^2 = _
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 ku),sq ht.2]
    exact u.symm
  have et : b z = t := by
    change (x 2 / k r)^2 = _
    rw [div_pow,div_eq_iff (pow_ne_zero 2 kv),sq hr.2]
    exact v.symm
  refine ⟨z,?_,?_⟩
  · refine ⟨z 2,?_,foot z,⟨pt_plane2 _ _,?_⟩,rfl⟩
    · have htz : (z 2)^2 ≤ 1 := et.le.trans ht.2
      constructor <;> nlinarith [sq_nonneg (z 2-1),sq_nonneg (z 2+1)]
    · rw [squareSum02]
      exact er.le.trans hr.2
  · rw [bend,er,et]
    change pt (k t * (x 0 / k t)) (k t * (x 1 / k t)) (k r * (x 2 / k r)) 0 0 = _
    rw [mul_div_cancel₀ _ ku,mul_div_cancel₀ _ ku,mul_div_cancel₀ _ kv]
    exact unpack3 hx.1

theorem smooth : SmoothOn bend bar := by
  have tu : SmoothOn (fun x => k (b x)) bar :=
    (Round.smooth_root (f := fun x => 1 - b x / 2) (by unfold b; fun_prop)
      (fun _ hx => by linarith [(on_bar hx).2.2])).1
  have tv : SmoothOn (fun x => k (a x)) bar :=
    (Round.smooth_root (f := fun x => 1 - a x / 2) (by unfold a; fun_prop)
      (fun _ hx => by linarith [(on_bar hx).2.1])).1
  let f (z : (ℝ × ℝ) × V) := pt (z.1.1*z.2 0) (z.1.1*z.2 1) (z.1.2*z.2 2) 0 0
  have hf : ContDiff ℝ ∞ f := by apply smooth_code <;> fun_prop
  exact smooth_eval hf (smooth_pair (smooth_pair tu tv) (SmoothOn.id _))

theorem homeo : TopIso bend bar (disk 3) :=
  TopIso.of_compact compact_bar smooth.continuousOn maps inj onto

def endMap (s : ℝ) := bend ∘ panel s

theorem ends {s : ℝ} (hs : s ^ 2 = 1) : IsEmb (endMap s) (disk 2) (sphere 2) := by
  let j := fun z : V => pt (z 0 / k 1) (z 1 / k 1) 0 0 0
  refine ⟨?_,smooth.comp (panel_emb hs).smooth (panel_maps hs),j,?_,.of_contDiff ?_⟩
  · intro x hx
    have hh := panel_maps hs hx
    refine ⟨(maps hh).1,?_⟩
    change squareSum 0 3 (bend (panel s x)) = 1
    rw [radius hh,show b (panel s x) = 1 from hs]
    ring
  · intro x hx
    change pt ((k (s^2) * x 0) / k 1) ((k (s^2) * x 1) / k 1) 0 0 0 = x
    have h := (range (r := 1) le_rfl).ne'
    rw [hs,mul_div_cancel_left₀ _ h,mul_div_cancel_left₀ _ h]
    exact unpack2 hx.1
  · apply smooth_code <;> fun_prop

end Brunnian.Bing.BarMap
