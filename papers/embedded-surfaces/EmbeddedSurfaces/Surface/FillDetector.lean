import EmbeddedSurfaces.Surface.FillChain
import EmbeddedSurfaces.Geometry.SeedTubeMark

/-! The negative-real fiber of a circle-valued map detects each doubled gap. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped ComplexConjugate
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace Detector
variable {g : ℕ} (i : Fin g)
def a := center i
def b := (gap i).hi+1

theorem width : 1 < b i-a i := by
  have h := (gap i).ordered; rw [gap_lo] at h; unfold b a; linarith

def relative (c : ℝ) (p : surface g) : ℂ := ⟨p.val.1-c,p.val.2.1⟩
def raw : C(surface g,ℂ) := ⟨fun p => relative (a i) p * conj (relative (b i) p),by
  have c (v : ℝ) : Continuous (relative (g:=g) v) := by
    apply Complex.equivRealProdCLM.symm.continuous.comp (show Continuous (fun p : surface g => (p.val.1-v,p.val.2.1)) by fun_prop)
  exact (c (a i)).mul (Complex.continuous_conj.comp (c (b i)))⟩

private theorem a_bound (p : surface g) : 1≤(p.val.1-a i)^2+p.val.2.1^2 := by
  have h:=(Cycles.surface_domain p).2 i
  change 0≤(p.val.1-a i)^2+p.val.2.1^2-1 at h; linarith

private theorem b_bound (p : surface g) : 1≤(p.val.1-b i)^2+p.val.2.1^2 := by
  by_cases hj : i.val+1<g
  · let j : Fin g:=⟨_,hj⟩
    have bEq : b i=a j := by unfold b a; rw [consecutive_end (i:=i) (j:=j) rfl]; ring
    rw [bEq]; exact a_bound j p
  · have h : g=i.val+1 := by have:=i.isLt; omega
    have hv : (g:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast h
    have e : b i=radius g+1 := by unfold b; rw [gap_hi,ite_eq_right hj]; unfold radius center; linarith
    rw [e]
    have o:=(Cycles.surface_domain p).1
    change 0≤(radius g)^2-p.val.1^2-p.val.2.1^2 at o
    have le : p.val.1≤radius g := (abs_le.mp (by rw [←abs_of_pos (radius_pos g),←sq_le_sq]; nlinarith [sq_nonneg p.val.2.1])).2
    nlinarith [sq_nonneg (p.val.1-radius g),sq_nonneg p.val.2.1]

theorem nz (p : surface g) : raw i p≠0 := by
  have n (c : ℝ) (h : 1≤(p.val.1-c)^2+p.val.2.1^2) : relative c p≠0 := by
    intro e
    have re : p.val.1-c=0 := congrArg Complex.re e
    have im : p.val.2.1=0 := congrArg Complex.im e
    rw [re,im] at h; norm_num at h
  exact mul_ne_zero (n _ (a_bound i p)) ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (n _ (b_bound i p)))

def phase : C(surface g,Circle) := Tube.complexDirection (raw i) (nz i)

theorem neg_fiber (p : surface g) (h : phase i p=(-1:Circle)) : p∈range (gap i).seam := by
  have e := congrArg (fun z : Circle => (z:ℂ)) h
  change ‖raw i p‖⁻¹ • raw i p = (-1:ℂ) at e
  have norm :=norm_pos_iff.mpr (nz i p)
  have re :=congrArg Complex.re e
  have im :=congrArg Complex.im e
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,neg_zero] at re im
  change ‖raw i p‖⁻¹*((p.val.1-a i)*(p.val.1-b i)-p.val.2.1*(-p.val.2.1)) = -1 at re
  change ‖raw i p‖⁻¹*((p.val.1-a i)*(-p.val.2.1)+p.val.2.1*(p.val.1-b i)) = 0 at im
  have w:=width i
  have im0:= (mul_eq_zero.mp im).resolve_left (inv_pos.mpr norm).ne'
  have y0 : p.val.2.1=0 := by
    have e : (a i-b i)*p.val.2.1=0 := by linarith
    exact (mul_eq_zero.mp e).resolve_left (by linarith)
  rw [y0] at re
  have sign : (p.val.1-a i)*(p.val.1-b i)<0 := by
    by_contra! z; nlinarith [mul_nonneg (inv_pos.mpr norm).le z]
  have low : a i<p.val.1 := by
    by_contra! h; exact (not_le_of_gt sign) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  have high : p.val.1<b i := by
    by_contra! h; exact (not_le_of_gt sign) (mul_nonneg (by linarith) (by linarith))
  have A:=a_bound i p; have B:=b_bound i p
  rw [y0] at A B
  have h1 : 1≤p.val.1-a i := by
    have h : |(1:ℝ)|≤|p.val.1-a i| := sq_le_sq.mp (by nlinarith)
    simpa [abs_of_pos (sub_pos.mpr low)] using h
  have h2 : 1≤b i-p.val.1 := by
    have h : |(1:ℝ)|≤|p.val.1-b i| := sq_le_sq.mp (by nlinarith)
    simpa [abs_of_neg (sub_neg.mpr high)] using h
  rw [Span.seam_range,gap_lo]
  exact ⟨y0,by unfold a at h1; linarith,by unfold b at h2; linarith⟩

theorem on_a (z : Circle) : raw i (Cycles.holeCycle i z) = 1-((b i-a i:ℝ):ℂ)*(z:ℂ) := by
  have s:=Cycles.vector_sq z
  change (z:ℂ).re^2+(z:ℂ).im^2=1 at s
  apply Complex.ext
  · change (a i+(z:ℂ).re-a i)*(a i+(z:ℂ).re-b i)-(z:ℂ).im*(-(z:ℂ).im)=1-((b i-a i)*(z:ℂ).re-0*(z:ℂ).im)
    nlinarith
  · change (a i+(z:ℂ).re-a i)*(-(z:ℂ).im)+(z:ℂ).im*(a i+(z:ℂ).re-b i)=0-((b i-a i)*(z:ℂ).im+0*(z:ℂ).re)
    ring

theorem on_b {j : Fin g} (h : j.val=i.val+1) (z : Circle) :
    raw i (Cycles.holeCycle j z) = 1+((b i-a i:ℝ):ℂ)*(↑(z⁻¹):ℂ) := by
  have beq : center j=b i := by unfold b; rw [consecutive_end h]; ring
  have s:=Cycles.vector_sq z
  change (z:ℂ).re^2+(z:ℂ).im^2=1 at s
  rw [Circle.coe_inv_eq_conj]
  apply Complex.ext
  · change (center j+(z:ℂ).re-a i)*(center j+(z:ℂ).re-b i)-(z:ℂ).im*(-(z:ℂ).im)=1+((b i-a i)*(z:ℂ).re-0*(-(z:ℂ).im))
    rw [beq]; nlinarith
  · change (center j+(z:ℂ).re-a i)*(-(z:ℂ).im)+(z:ℂ).im*(center j+(z:ℂ).re-b i)=0+((b i-a i)*(-(z:ℂ).im)+0*(z:ℂ).re)
    rw [beq]; ring

end Detector
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Detector.neg_fiber
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Detector.on_a
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Detector.on_b
