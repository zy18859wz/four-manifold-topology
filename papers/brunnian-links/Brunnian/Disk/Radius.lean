module

public import Brunnian.Disk.Coordinates

/-!
# Changing one or both radii with fixed angular coordinates
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers

variable {a b : ℝ} {x : V}

def factor (t s : ℝ) := √(t/s)

theorem factor_sq (p : 0 < a) (q : 0 < b) : factor a b ^ 2 * b = a := by
  rw [factor,Real.sq_sqrt (div_pos p q).le,div_mul_cancel₀ _ q.ne']

theorem factor_one (p : 0 < a) : factor a a = 1 := by
  rw [factor,div_self p.ne',Real.sqrt_one]

theorem factor_cancel (p : 0 < a) (q : 0 < b) : factor a b * factor b a = 1 := by
  rw [factor,factor,← Real.sqrt_mul (div_pos p q).le,div_mul_div_cancel₀ q.ne',
    div_self p.ne',Real.sqrt_one]

def normal (a : ℝ) (x : V) := stretch (factor a (fstSq x)) 1 x

theorem normal_plane (a : ℝ) (x : V) : normal a x ∈ plane 4 := stretch_plane _ _ _

theorem first_normal (p : 0 < a) (q : 0 < fstSq x) : fstSq (normal a x) = a := by
  rw [normal,first_stretch,factor_sq p q]

theorem second_normal (a : ℝ) (x : V) : sndSq (normal a x) = sndSq x := by
  rw [normal,second_stretch,one_pow,one_mul]

theorem normal_one (hx : x ∈ plane 4) (p : 0 < fstSq x) : normal (fstSq x) x = x := by
  rw [normal,factor_one p,stretch_one hx]

theorem normal_cancel (hx : x ∈ plane 4) (p : 0 < a) (q : 0 < fstSq x) :
    normal (fstSq x) (normal a x) = x := by
  unfold normal
  rw [first_stretch,factor_sq p q]
  exact stretch_cancel hx (factor_cancel q p) (one_mul 1)

def radii (a b : ℝ) (x : V) :=
  stretch (factor a (fstSq x)) (factor b (sndSq x)) x

theorem radii_plane (a b : ℝ) (x : V) : radii a b x ∈ plane 4 := stretch_plane _ _ _

theorem first_radii (b : ℝ) (p : 0 < a) (q : 0 < fstSq x) : fstSq (radii a b x) = a := by
  rw [radii,first_stretch,factor_sq p q]

theorem second_radii (a : ℝ) (p : 0 < b) (q : 0 < sndSq x) : sndSq (radii a b x) = b := by
  rw [radii,second_stretch,factor_sq p q]

theorem radii_one (hx : x ∈ plane 4) (p : 0 < fstSq x) (q : 0 < sndSq x) :
    radii (fstSq x) (sndSq x) x = x := by
  rw [radii,factor_one p,factor_one q,stretch_one hx]

theorem radii_cancel (hx : x ∈ plane 4) (p : 0 < a) (q : 0 < b)
    (s : 0 < fstSq x) (t : 0 < sndSq x) :
    radii (fstSq x) (sndSq x) (radii a b x) = x := by
  unfold radii
  rw [first_stretch,factor_sq p s,second_stretch,factor_sq q t]
  exact stretch_cancel hx (factor_cancel s p) (factor_cancel t q)

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {f g : E → ℝ} {v : E → V}

theorem factor_sm (hf : SmoothOn f A) (hg : SmoothOn g A)
    (p : ∀ x ∈ A, 0 < f x) (q : ∀ x ∈ A, 0 < g x) :
    SmoothOn (fun x => factor (f x) (g x)) A :=
  (hf.div hg q).sqrt (fun x hx => div_pos (p x hx) (q x hx))

theorem normal_sm (hf : SmoothOn f A) (hv : SmoothOn v A)
    (p : ∀ x ∈ A, 0 < f x) (q : ∀ x ∈ A, 0 < fstSq (v x)) :
    SmoothOn (fun x => normal (f x) (v x)) A :=
  stretch_sm (factor_sm hf ((SmoothOn.of_contDiff first_sm).comp hv (mapsTo_univ _ _))
    p q) (SmoothOn.const _) hv

theorem radii_sm (hf : SmoothOn f A) (hg : SmoothOn g A) (hv : SmoothOn v A)
    (p : ∀ x ∈ A, 0 < f x) (q : ∀ x ∈ A, 0 < g x)
    (s : ∀ x ∈ A, 0 < fstSq (v x)) (t : ∀ x ∈ A, 0 < sndSq (v x)) :
    SmoothOn (fun x => radii (f x) (g x) (v x)) A :=
  stretch_sm (factor_sm hf ((SmoothOn.of_contDiff first_sm).comp hv (mapsTo_univ _ _)) p s)
    (factor_sm hg ((SmoothOn.of_contDiff second_sm).comp hv (mapsTo_univ _ _)) q t) hv

omit [NormedSpace ℝ E] in
theorem radii_ct (hf : ContinuousOn f A) (hg : ContinuousOn g A) (hv : ContinuousOn v A)
    (s : ∀ x ∈ A, 0 < fstSq (v x)) (t : ∀ x ∈ A, 0 < sndSq (v x)) :
    ContinuousOn (fun x => radii (f x) (g x) (v x)) A :=
  stretch_smooth.continuous.comp_continuousOn
    ((hf.div (first_sm.continuous.comp_continuousOn hv) (fun _ h => (s _ h).ne')).sqrt.prodMk
      ((hg.div (second_sm.continuous.comp_continuousOn hv) (fun _ h => (t _ h).ne')).sqrt.prodMk hv))

end Smooth
end Brunnian.Relative.Tube
