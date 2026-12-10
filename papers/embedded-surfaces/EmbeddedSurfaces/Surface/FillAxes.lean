import EmbeddedSurfaces.Geometry.SeedSmoothLevelComponent
import EmbeddedSurfaces.Surface.FillOrdered

/-! Both coordinate planes cutting out the chain circles are transverse to
the polynomial seed. Reflection in the plane negates its normal derivative
while leaving the defining function unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.Axes

private theorem regular_of_even (g : ℕ) (f : Space →L[ℝ] ℝ) (v : Space) (one : f v=1)
    (even : ∀ p, f p=0 → ∀ s : ℝ, level g (p + (-s) • v)=level g (p+s • v)) :
    SmoothLevel.Regular g f := by
  intro p _ zero t eqn
  let A (x : ℝ) := p+x • v
  have line : HasDerivAt A v 0 := by
    change HasDerivAt (fun x : ℝ => p + x • v) v 0
    simpa only [one_smul,zero_add,Pi.add_def,id_eq] using ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v))
  have at0 : A 0=p := by simp [A]
  let d:=fderiv ℝ (level g) p v
  have h : HasDerivAt (level g ∘ A) d 0 := by
    have df := ((level_smooth g).differentiable (by simp) (A 0)).hasFDerivAt
    simpa only [at0,d] using df.comp_hasDerivAt 0 line
  have hn : HasDerivAt (level g ∘ A) (-d) 0 := by
    have side : ((level g ∘ A) ∘ fun x : ℝ => -x)=level g ∘ A := funext (even p zero)
    have hn : HasDerivAt (level g ∘ A) d (- (0:ℝ)) := by simpa using h
    simpa only [side,neg_one_mul,mul_neg_one] using hn.comp 0 (hasDerivAt_id (0:ℝ)).neg
  have dz : d=0 := by linarith [h.unique hn]
  have hfv := congrArg (fun L : Space →L[ℝ] ℝ => L v) eqn
  change fderiv ℝ f p v=t*d at hfv
  rw [f.fderiv,one,dz,mul_zero] at hfv
  exact one_ne_zero hfv

def Y : Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
def Z : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

def yLevel (g : ℕ) : SmoothLevel.Data g where
  f := Y
  smooth:=Y.contDiff
  regular:=regular_of_even g Y (0,1,0) rfl (by
    rintro ⟨x,y,z⟩ hy s
    change y=0 at hy; subst y
    simp [level,xy,profile,outer,hole,smul_eq_mul])

def zLevel (g : ℕ) : SmoothLevel.Data g where
  f := Z
  smooth:=Z.contDiff
  regular:=regular_of_even g Z (0,0,1) rfl (by
    rintro ⟨x,y,z⟩ hz s
    change z=0 at hz; subst z
    simp [level,xy,smul_eq_mul])

end EmbeddedSurfaces.Geometry.Seed.FillChain.Axes
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Axes.yLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Axes.zLevel
