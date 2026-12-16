module

public import Brunnian.AppendixTube.Boundary
public import Brunnian.AppendixTube.Embedding

/-!
# A smooth extension of the radial cylinder

The interval is the middle portion of a smoothly embedded copy of
the product with the entire real line. Its inverse is obtained by
taking the real coordinate along the given unit complex direction.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Appendix Manifold
open scoped Manifold ContDiff

def axis (z : Circle) (t : ℝ) : ℂ := t • z.val

def along (z : Circle) (w : ℂ) : ℝ := (w * z.val⁻¹).re

@[simp] theorem along_axis (z : Circle) (t : ℝ) : along z (axis z t) = t := by
  rw [along,axis,Complex.real_smul,mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero z),
    mul_one,Complex.ofReal_re]

theorem along_smooth (z : Circle) : ContDiff ℝ ∞ (along z) :=
  Complex.reCLM.contDiff.comp (contDiff_id.mul contDiff_const)

theorem axis_smooth (z : Circle) : ContDiff ℝ ∞ (axis z) :=
  contDiff_id.smul contDiff_const

theorem axis_emb (z : Circle) : IsEmbedding (axis z) :=
  IsEmbedding.of_leftInverse (f := along z) (along_axis z) (along_smooth z).continuous
    (axis_smooth z).continuous

namespace Tubes
variable {n m : ℕ} {L : Link n m} (T : Tubes L)

def wholeRay (i : Fin m) (z : Circle) : S n × ℝ → S (n+2) :=
  T.map i ∘ Prod.map id (axis z)

@[simp] theorem wholeRay_radial (i : Fin m) (z : Circle) (p : S n × unitInterval) :
    T.wholeRay i z (p.1,p.2.val) = T.radial i z p := rfl

def rayBack (i : Fin m) (z : Circle) (y : S (n+2)) : S n × ℝ :=
  ((T.inverse i y).1,along z (T.inverse i y).2)

theorem rayBack_left (i : Fin m) (z : Circle) :
    LeftInverse (T.rayBack i z) (T.wholeRay i z) := by
  rintro ⟨x,t⟩
  simp only [rayBack,wholeRay,comp_apply,T.inverse_left,Prod.map_apply,id_eq,along_axis]

theorem smooth_wholeRay (h : T.Smooth) (i : Fin m) (z : Circle) :
    IsSmoothEmbedding ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+2)) ∞ (T.wholeRay i z) := by
  refine product_embedding ((T.op i).isEmbedding.comp
    (IsEmbedding.id.prodMap (axis_emb z))) ?_ ?_ (T.rayBack_left i z)
  · exact (h i).contMDiff.comp (contMDiff_fst.prodMk
      ((axis_smooth z).contMDiff.comp contMDiff_snd))
  intro p
  have s := T.inverse_smooth h i (p.1,axis z p.2)
  exact s.fst.prodMk ((along_smooth z).contMDiff.contMDiffAt.comp
    (T.map i (p.1,axis z p.2)) (f := fun y => (T.inverse i y).2) s.snd)

end Tubes
end Brunnian.AppendixTube
