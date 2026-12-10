import ReflectionTransfer
import EmbeddedSurfaces.Algebra.OddDoublePresentation

/-! Reflection of the odd stable loop after matching both pages and its signed based traversal. -/
noncomputable section
namespace EmbeddedSurfaces.ReflectionTransfer
open VerticalSeed RecognizedTower SurgerySpan DoubleEmbedding Amalgam
universe u
variable {U P G : Type*} [Group U] [Group P] [Group G]
variable {a k k₂ : MarkedGroup.{u}} (f : Horizontal U a) (C : Subgroup U)
    (γ : Multiplicative ℤ ≃* C) (kn : KnotDatum k)
    (W : Subgroup U) (η : Multiplicative ℤ ≃* W) (kn₂ : KnotDatum k₂)
local notation "f₁" => afterFirst f C γ kn
local notation "V" => W.map (incl C)
local notation "γ₂" => secondCoordinate C W η
local notation "L₂" => L (k:=k₂) f₁ V γ₂
local notation "p₀" => L (k:=k) f C γ
local notation "long₁" => L₂ (lon f C γ kn)
local notation "long₂" => lon f₁ V γ₂ kn₂

theorem via_hnn (ρ : P →* G) (S : P ≃* OddDouble.Surface C W)
    (A : G ≃* amb (k:=k₂) f₁ V γ₂) (d : P) (eqn : S d=OddDouble.stableLoop C W)
    (top : ∀ x, A (ρ (S.symm (OddDouble.upper C W x)))=L₂ (p₀ (f.ι x)))
    (bot : ∀ x, A (ρ (S.symm (OddDouble.lower C W x)))=MulAut.conj long₁ (L₂ (p₀ (f.ι x))))
    (curve : A (ρ d)=long₂ * long₁⁻¹) : CurveRecovery.reflectsCyclicConjugates ρ d := by
  let g := (odd f C γ kn W η kn₂).ι
  have base (x : Double C) : g (HNNExtension.of x)=L₂ (extension f C γ kn (embed C x)) := by
    change extension f₁ V γ₂ kn₂ (OddDouble.embed C W (HNNExtension.of x))=_
    rw [OddDouble.embed_base,extension_base]; rfl
  have agree : (A.toMonoidHom.comp ρ).comp S.symm.toMonoidHom=g := by
    apply OddDouble.pages_ext C W
    · intro x
      exact (top x).trans ((base _).trans (by rw [embed_left,extension_base])).symm
    · intro x
      refine (bot x).trans ((base _).trans ?_).symm
      rw [embed_right]
      simp only [MulAut.conj_apply,map_mul,map_inv,extension_stable,extension_base]
      let j := lon f C γ kn
      let k := p₀ (f.ι x)
      change L₂ (j*k*j⁻¹)=L₂ j*L₂ k*(L₂ j)⁻¹
      exact ((L₂).map_mul _ _).trans (congrArg₂ (·*·) ((L₂).map_mul j k) ((L₂).map_inv j))
    · change A (ρ (S.symm (OddDouble.stableLoop C W)))=g _
      rw [←eqn,MulEquiv.symm_apply_apply,curve]
      rw [eqn]
      exact (odd_first_word f C γ kn W η kn₂).symm
  apply pull ρ g S A _ d
  · rw [eqn]; exact odd_reflection f C γ kn W η kn₂
  · intro x
    have hh := DFunLike.congr_fun agree (S x)
    change A (ρ (S.symm (S x)))=g (S x) at hh
    rwa [MulEquiv.symm_apply_apply] at hh
end EmbeddedSurfaces.ReflectionTransfer
#print axioms EmbeddedSurfaces.ReflectionTransfer.via_hnn
