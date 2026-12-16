module

public import Brunnian.Relative.Systems

/-! # Local algebra of smooth extensions along an arbitrary subset -/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothOn

open Set Function KnotUnits Stereo
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f g : E → ℝ}

theorem const (c : ℝ) : SmoothOn (fun _ => c) s := of_contDiff contDiff_const

theorem combine {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E → F} {b : E → G}
    (ha : SmoothOn a s) (hb : SmoothOn b s) : SmoothOn (fun x => (a x,b x)) s := by
  intro x hx
  obtain ⟨U,hu,hxU,i,hi,ei⟩ := ha x hx
  obtain ⟨W,hw,hxW,j,hj,ej⟩ := hb x hx
  refine ⟨U ∩ W,hu.inter hw,⟨hxU,hxW⟩,fun y => (i y,j y),
    (hi.mono inter_subset_left).prodMk (hj.mono inter_subset_right),?_⟩
  intro y hy
  exact Prod.ext (ei ⟨hy.1,hy.2.1⟩) (ej ⟨hy.1,hy.2.2⟩)

theorem add (hf : SmoothOn f s) (hg : SmoothOn g s) :
    SmoothOn (fun x => f x + g x) s := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  exact (of_contDiff (s := univ) h).comp (hf.combine hg) (mapsTo_univ _ _)

theorem sub (hf : SmoothOn f s) (hg : SmoothOn g s) :
    SmoothOn (fun x => f x - g x) s := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  exact (of_contDiff (s := univ) h).comp (hf.combine hg) (mapsTo_univ _ _)

theorem mul (hf : SmoothOn f s) (hg : SmoothOn g s) :
    SmoothOn (fun x => f x * g x) s := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  exact (of_contDiff (s := univ) h).comp (hf.combine hg) (mapsTo_univ _ _)

theorem pow (hf : SmoothOn f s) (n : ℕ) : SmoothOn (fun x => f x ^ n) s := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t ^ n) := by fun_prop
  exact (of_contDiff (s := univ) h).comp hf (mapsTo_univ _ _)

theorem sqrt (hf : SmoothOn f s) (hp : ∀ x ∈ s, 0 < f x) :
    SmoothOn (fun x => √(f x)) s := by
  have h : SmoothOn (fun t : ℝ => √t) (Ioi 0) := by
    intro x hx
    refine ⟨Ioi 0,isOpen_Ioi,hx,_,contDiffOn_id.sqrt ?_,fun _ _ => rfl⟩
    exact fun _ ht => (mem_Ioi.mp ht).ne'
  exact h.comp hf fun x hx => hp x hx

theorem div (hf : SmoothOn f s) (hg : SmoothOn g s) (hp : ∀ x ∈ s, 0 < g x) :
    SmoothOn (fun x => f x / g x) s := by
  let U := {p : ℝ × ℝ | 0 < p.2}
  have h : SmoothOn (fun p : ℝ × ℝ => p.1 / p.2) U := by
    intro x hx
    refine ⟨U,isOpen_lt continuous_const continuous_snd,hx,_,contDiffOn_fst.div
      contDiffOn_snd ?_,fun _ _ => rfl⟩
    exact fun p ht => (show 0 < p.2 from ht).ne'
  exact h.comp (hf.combine hg) fun x hx => hp x hx

theorem point {a b c d e : E → ℝ} (ha : SmoothOn a s) (hb : SmoothOn b s)
    (hc : SmoothOn c s) (hd : SmoothOn d s) (he : SmoothOn e s) :
    SmoothOn (fun x => pt (a x) (b x) (c x) (d x) (e x)) s := by
  let P := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    pt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have h : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    unfold P pt
    split_ifs <;> fun_prop
  exact (of_contDiff (s := univ) h).comp
    (ha.combine (hb.combine (hc.combine (hd.combine he)))) (mapsTo_univ _ _)

end Brunnian.SmoothOn

