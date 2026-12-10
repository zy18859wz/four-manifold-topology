import EmbeddedSurfaces.Geometry.SeedCycles

/-! Doubled intervals on the real axis of the polynomial seed surface. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain

structure Span (g : ℕ) where
  lo : ℝ
  hi : ℝ
  ordered : lo < hi
  factor : ℝ → ℝ
  continuous : Continuous factor
  positive : ∀ x ∈ Icc lo hi, 0 < factor x
  profile_eq : ∀ x, profile g (x,0) = (x-lo)*(hi-x)*factor x

namespace Span
variable {g : ℕ} (s : Span g)

def width := (s.hi-s.lo)/2
def abscissa (u : ℝ) := s.lo+(1+u)*s.width

theorem width_pos : 0<s.width := by unfold width; linarith [s.ordered]
theorem re_bound (z : Circle) : -1 ≤ (z:ℂ).re ∧ (z:ℂ).re ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))

theorem abscissa_mem {u : ℝ} (h : -1 ≤ u ∧ u ≤ 1) : s.abscissa u ∈ Icc s.lo s.hi := by
  obtain ⟨h₀,h₁⟩:=h
  have h₂ := mul_nonneg (show 0≤1+u by linarith) s.width_pos.le
  have h₃ := mul_nonneg (show 0≤1-u by linarith) s.width_pos.le
  unfold abscissa
  constructor
  · linarith
  · unfold width at *; linarith

def pointAt (z : Circle) : Space :=
  (s.abscissa (z:ℂ).re, 0, s.width * Real.sqrt (s.factor (s.abscissa (z:ℂ).re)) * (z:ℂ).im)

theorem point_mem (z : Circle) : s.pointAt z ∈ surface g := by
  let x := s.abscissa (z:ℂ).re
  have hf := Real.sq_sqrt (s.positive x (s.abscissa_mem (re_bound z))).le
  have hs := Cycles.vector_sq z
  change (z:ℂ).re^2 + (z:ℂ).im^2 = 1 at hs
  change (s.width * Real.sqrt (s.factor x) * (z:ℂ).im)^2-profile g (x,0)=0
  rw [s.profile_eq,mul_pow,mul_pow,hf]
  have h : x-s.lo = (1+(z:ℂ).re)*s.width := by dsimp [x,abscissa]; ring
  have j : s.hi-x = (1-(z:ℂ).re)*s.width := by dsimp [x,abscissa,width]; ring
  rw [h,j,show (z:ℂ).im^2 = 1-(z:ℂ).re^2 by linarith]
  ring

def seam : C(Circle,surface g) where
  toFun z := ⟨s.pointAt z,s.point_mem z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h := s.continuous
    unfold pointAt abscissa; fun_prop

theorem seam_embedding : IsClosedEmbedding s.seam := by
  apply s.seam.continuous.isClosedEmbedding
  intro z w e
  have ex := congrArg (fun p : surface g => p.val.1) e
  change s.abscissa (z:ℂ).re=s.abscissa (w:ℂ).re at ex
  have re : (z:ℂ).re=(w:ℂ).re := by
    unfold abscissa at ex
    have := mul_right_cancel₀ s.width_pos.ne' (add_left_cancel ex)
    linarith
  have ey := congrArg (fun p : surface g => p.val.2.2) e
  change s.width*Real.sqrt (s.factor (s.abscissa (z:ℂ).re))*(z:ℂ).im
    =s.width*Real.sqrt (s.factor (s.abscissa (w:ℂ).re))*(w:ℂ).im at ey
  rw [←re] at ey
  exact Subtype.ext (Complex.ext re (mul_left_cancel₀ (mul_pos s.width_pos
    (Real.sqrt_pos.mpr (s.positive _ (s.abscissa_mem (re_bound z))))).ne' ey))

theorem seam_range (p : surface g) : p ∈ range s.seam ↔ p.val.2.1=0 ∧ p.val.1 ∈ Icc s.lo s.hi := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨rfl,s.abscissa_mem (re_bound z)⟩
  · rintro ⟨hY,hX⟩
    let x:=p.val.1
    let f:=Real.sqrt (s.factor x)
    let u:=(x-s.lo)/s.width-1
    let v:=p.val.2.2/(s.width*f)
    have hW:=s.width_pos.ne'
    have hF : f≠0 := (Real.sqrt_pos.mpr (s.positive x hX)).ne'
    have hFs : f^2=s.factor x := Real.sq_sqrt (s.positive x hX).le
    have hZ := sub_eq_zero.mp p.property
    change p.val.2.2^2=profile g (x,p.val.2.1) at hZ
    rw [hY,s.profile_eq,← hFs] at hZ
    have hW' : 2*s.width=s.hi-s.lo := by unfold width; ring
    have hh : u^2+v^2=1 := by
      dsimp only [u,v]
      field_simp
      linear_combination (norm := ring_nf) hZ + (s.lo-x)*f^2*hW'
    let z:=Cycles.circle u v hh
    have ax : s.abscissa u=x := by dsimp [abscissa,u]; field_simp; ring
    refine ⟨z,Subtype.ext (Prod.ext ?_ (Prod.ext hY.symm ?_))⟩
    · exact ax
    · change s.width*Real.sqrt (s.factor (s.abscissa u))*v=_
      rw [ax]; change s.width*f*(p.val.2.2/(s.width*f))=_
      field_simp

end Span
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Span.seam_embedding
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Span.seam_range
