module

public import Brunnian.AppendixTube.SmoothRay

/-!
# The negative real level is exactly a radial cylinder near the link

The tube lemma supplies a common positive radius along a whole compact
component. With the linear model on that tube, the negative real ray
has preimage the initial part of the radial cylinder at angle π.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix unitInterval

def minus : Circle := ⟨-1,mem_sphere_zero_iff_norm.mpr (by simp)⟩

@[simp] theorem minus_coe : minus.val = -1 := rfl

theorem negative_axis (w : ℂ) :
    ((2*w).im = 0 ∧ (2*w).re ≤ 0) ↔ w = ‖w‖ • minus.val := by
  rw [minus_coe,Complex.real_smul,mul_neg_one]
  constructor
  · rintro ⟨a,b⟩
    have v : w.im = 0 := by
      norm_num [Complex.mul_im] at a
      linarith
    have u : w.re ≤ 0 := by
      norm_num [Complex.mul_re] at b
      linarith
    have e : (w.re : ℂ) = w := Complex.ext rfl (by rw [Complex.ofReal_im,v])
    have k : ‖w‖ = -w.re := by
      calc ‖w‖ = ‖(w.re:ℂ)‖ := congrArg norm e.symm
           _ = -w.re := by rw [Complex.norm_real,Real.norm_of_nonpos u]
    rw [k,Complex.ofReal_neg,neg_neg,e]
  intro h
  have a : w.re = -‖w‖ := by
    exact (congrArg Complex.re h).trans (by simp)
  have b : w.im = 0 := (congrArg Complex.im h).trans (by simp)
  norm_num [Complex.mul_re,Complex.mul_im,b]
  linarith [norm_nonneg w]

namespace Tubes
variable {n m : ℕ} {L : Link n m} (T : Tubes L)

def smallTube (i : Fin m) (r : ℝ) : Set (S (n+2)) :=
  T.map i '' (univ ×ˢ Metric.closedBall (0:ℂ) r)

def initialRay (i : Fin m) (r : ℝ) : Set (S (n+2)) :=
  T.radial i minus '' {p | p.2.val ≤ r}

theorem uniform_radius (i : Fin m) {P : S (n+2) → Prop}
    (h : ∀ x ∈ L.component i, ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ u w, ‖w‖ ≤ r → P (T.map i (u,w)) := by
  let N := (T.map i) ⁻¹' interior {y | P y}
  have o : IsOpen N := isOpen_interior.preimage (T.op i).continuous
  have a : univ ×ˢ ({0} : Set ℂ) ⊆ N := by
    rintro ⟨u,w⟩ ⟨_,e⟩
    change w = 0 at e
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h _ ⟨u,(T.core i u).symm⟩)
  obtain ⟨U,V,_,v,lu,lv,b⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton o a
  obtain ⟨δ,d,s⟩ := Metric.isOpen_iff.mp v (0:ℂ) (lv (mem_singleton _))
  refine ⟨min (δ/2) (1/2),lt_min (half_pos d) (by norm_num),min_le_right _ _,?_⟩
  intro u w hw
  have k : ‖w‖ < δ := (hw.trans (min_le_left _ _)).trans_lt (half_lt_self d)
  exact interior_subset (b (show (u,w) ∈ U ×ˢ V from
    ⟨lu (mem_univ u),s (mem_ball_zero_iff.mpr k)⟩))

theorem initialRay_spec (i : Fin m) {r : ℝ} (hr : r ≤ 1) {V : Set (S (n+2))}
    (h : ∀ u w, ‖w‖ ≤ r →
      (T.map i (u,w) ∈ V ↔ ((2*w).im = 0 ∧ (2*w).re ≤ 0))) :
    V ∩ T.smallTube i r = T.initialRay i r := by
  ext y
  constructor
  · rintro ⟨a,⟨u,w⟩,hw,rfl⟩
    have b : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw.2
    have k := (negative_axis w).mp ((h u w b).mp a)
    let t : I := ⟨‖w‖,norm_nonneg _,b.trans hr⟩
    exact ⟨(u,t),b,congrArg (fun z => T.map i (u,z)) k.symm⟩
  · rintro ⟨⟨u,t⟩,a,rfl⟩
    have b : ‖t.val • minus.val‖ ≤ r := (radius minus t).le.trans a
    refine ⟨(h u _ b).mpr ((negative_axis _).mpr ?_),
      (u,t.val • minus.val),⟨mem_univ u,mem_closedBall_zero_iff.mpr b⟩,rfl⟩
    rw [radius]

end Tubes
end Brunnian.AppendixTube
