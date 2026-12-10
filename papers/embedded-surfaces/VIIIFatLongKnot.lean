import VIIIKnotReflection

/-! Convert a usual open framed long cylinder, standard off the unit
interval, into the radius and end coordinates used in rim replacement. -/
noncomputable section
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.FatLong
open Rim Rim.Cutoff

/-- Interior coordinates of an ordinary fat long knot with normal radius
two. Only the support and the input domain are prescribed. -/
structure Cylinder where
  chart : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞
  domain : chart.source = univ ×ˢ Metric.ball (0:ℂ) 2
  support : ∀ u,1≤|u| → ∀ z, ‖z‖<2 → chart (u,z)=(u,z)

variable (B : Cylinder)
private theorem mem0 (x : ℝ) : (x,(0:ℂ))∈B.chart.source := by simp [B.domain,Metric.mem_ball]

def axis : LongArc where
  arc t := B.chart (t,0)
  injective _ _ h := congrArg Prod.fst (B.chart.injOn (mem0 B _) (mem0 B _) h)
  straightOutside t ht := B.support t ht 0 (by norm_num)
  localForm t := ⟨B.chart,mem0 B t, Filter.EventuallyEq.rfl⟩

variable {k : LongArc} (s : Cutoff k)
private def width (t : ℝ) : ℝ :=
  1+s.radius*Real.smoothTransition ((t^2-s.radius^2)/(s.d^2-s.radius^2))

private theorem denom : 0<s.d^2-s.radius^2 := by
  dsimp [Cutoff.d]; nlinarith [s.large]
private theorem positive (t : ℝ) : 0<width s t := by
  dsimp [width]
  have hr : 0 ≤ s.radius := by linarith [s.large]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr (Real.smoothTransition.nonneg _))
private theorem width_smooth : ContDiff ℝ ∞ (width s) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))
private theorem width_inside {t : ℝ} (h : |t|≤s.radius) : width s t=1 := by
  have h₂ : t^2 ≤ s.radius^2 := by
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg t) h 2)
  simp [width,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) (denom s).le)]
private theorem width_outside {t : ℝ} (h : s.d≤|t|) : width s t=s.d := by
  have h₂ : s.d^2≤t^2 := by simpa [sq_abs] using (pow_le_pow_left₀ (s.hd.le) h 2)
  have h₁ : 1≤(t^2-s.radius^2)/(s.d^2-s.radius^2) := (one_le_div (denom s)).mpr (by linarith)
  rw [width,Real.smoothTransition.one_of_one_le h₁,mul_one,Cutoff.d,add_comm]

/-- This ambient diffeomorphism expands the normal radius on the ends.
It fixes every point of the core. -/
def resize : Slice ≃ₘ⟮sliceModel,sliceModel⟯ Slice where
  toFun p := (p.1,width s p.1 • p.2)
  invFun p := (p.1,(width s p.1)⁻¹ • p.2)
  left_inv p := by simp [(positive s _).ne']
  right_inv p := by simp [(positive s _).ne']
  contMDiff_toFun := (contDiff_fst.prodMk (((width_smooth s).comp contDiff_fst).smul contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk ((((width_smooth s).inv (fun t => (positive s t).ne')).comp contDiff_fst).smul contDiff_snd)).contMDiff

def framing (s : Cutoff (axis B)) : FramedTube s where
  tube := B.chart.trans (resize s).toPartialDiffeomorph
  domain := by ext p; change (p∈B.chart.source ∧ _ ∈ univ) ↔ _; simp [B.domain]
  center t := by
    by_cases h : |t|≤1
    · have bound := s.bounded t h
      have ht : |(B.chart (t,0)).1|≤s.radius :=
        (le_max_left _ _ : ‖(B.chart (t,0)).1‖ ≤ max _ ‖(B.chart (t,0)).2‖).trans bound
      change (_,width s _ • _) = B.chart (t,0)
      simp [width_inside s ht]
    · have h₁ := B.support t (le_of_not_ge h) 0 (by norm_num)
      change resize s (B.chart (t,0))=B.chart (t,0)
      rw [h₁]
      change (t,width s t • (0:ℂ))=_
      simp
  ends u hu z hz := by
    have h := B.support u ((s.large.trans s.hr.le).trans hu) z hz
    change resize s (B.chart (u,z))=_
    rw [h]
    change (u,width s u • z)=_
    rw [width_outside s hu]

/-- All cutoff bounds and the end radius are constructed from a usual
framed long cylinder. The image of its central line is unchanged. -/
def presentation {K : ClassicalKnot} (p : StandardSphere 1) (L : Euclid 1 ≃L[ℝ] ℝ)
    (J : Euclid 3 ≃L[ℝ] Slice)
    (image : range (fun t : ℝ=> B.chart (t,0))=range (puncturedKnot K p L J)) :
    FramedPresentation K :=
  let s := Classical.choice (Cutoff.exists_for (axis B))
  ⟨axis B,s,framing B s,p,L,J,image⟩

end EmbeddedSurfaces.Geometry.KnotChoice.FatLong
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.FatLong.framing
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.FatLong.presentation
