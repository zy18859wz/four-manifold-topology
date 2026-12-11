import SurfaceConcordance.SevenWhole

/-! Transport every continuous image-track obstruction through the
canonical smooth-interior recoding, also after adjoining a factor. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Set Topology Geometric SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S W X Y : Type*} [TopologicalSpace S] [TopologicalSpace W]
    [TopologicalSpace X] [TopologicalSpace Y]

theorem no_injective_change (d : X ≃ₜ Y) (f g : C(S,X)) :
    (∀ A : Track ((changeMap d).comp f) ((changeMap d).comp g), ¬ Function.Injective A.map) ↔
    (∀ A : Track f g, ¬ Function.Injective A.map) := by
  constructor
  · intro bad A inj
    exact bad (A.intoAmbient (changeMap d)) (change_target_injective (changeMap d) d.injective A inj)
  · intro bad A inj
    have cancel (a : C(S,X)) : (changeMap d.symm).comp ((changeMap d).comp a) = a :=
      ContinuousMap.ext fun x => d.symm_apply_apply (a x)
    have neg : ∀ T : Track ((changeMap d.symm).comp ((changeMap d).comp f))
        ((changeMap d.symm).comp ((changeMap d).comp g)), ¬ Function.Injective T.map := by
      rwa [cancel,cancel]
    exact neg (A.intoAmbient (changeMap d.symm))
      (change_target_injective (changeMap d.symm) d.symm.injective A inj)

variable [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    (f g : C(S,space (𝓡 4) W))


theorem whole_noninjective :
    (∀ A : Track ((SmoothInterior.inclusion (𝓡 4) W).comp f) ((SmoothInterior.inclusion (𝓡 4) W).comp g), ¬ Function.Injective A.map) ↔
    (∀ A : Track f g, ¬ Function.Injective A.map) := by
  letI := euclidean (𝓡 4) W
  exact no_injective_change (fullInterior W).symm.toHomeomorph f g

theorem whole_noninjective_product (E : Type*) [TopologicalSpace E] [Zero E] :
    (∀ A : Track (zeroSection (E:=E) ((SmoothInterior.inclusion (𝓡 4) W).comp f)) (zeroSection (E:=E) ((SmoothInterior.inclusion (𝓡 4) W).comp g)),
      ¬ Function.Injective A.map) ↔
    (∀ A : Track (zeroSection (E:=E) f) (zeroSection (E:=E) g), ¬ Function.Injective A.map) := by
  letI := euclidean (𝓡 4) W
  exact no_injective_change ((fullInterior W).symm.toHomeomorph.prodCongr (Homeomorph.refl E))
    (zeroSection (E:=E) f) (zeroSection (E:=E) g)

/-- All three statements for an arbitrary terminal reparametrization
of the surface. There are no genericity or smoothness restrictions. -/
theorem whole_nonconcordance (φ : S ≃ₜ S) :
    ((∀ A : Track ((SmoothInterior.inclusion (𝓡 4) W).comp f) (((SmoothInterior.inclusion (𝓡 4) W).comp g).comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=ℝ) ((SmoothInterior.inclusion (𝓡 4) W).comp f))
        (zeroSection (E:=ℝ) (((SmoothInterior.inclusion (𝓡 4) W).comp g).comp (homeoMap φ))), ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) ((SmoothInterior.inclusion (𝓡 4) W).comp f))
        (zeroSection (E:=AddCircle (1:ℝ)) (((SmoothInterior.inclusion (𝓡 4) W).comp g).comp (homeoMap φ))),
        ¬ Function.Injective A.map)) ↔
    ((∀ A : Track f (g.comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=ℝ) f) (zeroSection (E:=ℝ) (g.comp (homeoMap φ))),
        ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) f)
        (zeroSection (E:=AddCircle (1:ℝ)) (g.comp (homeoMap φ))), ¬ Function.Injective A.map)) :=
  and_congr (whole_noninjective f (g.comp (homeoMap φ)))
    (and_congr (whole_noninjective_product f (g.comp (homeoMap φ)) ℝ)
      (whole_noninjective_product f (g.comp (homeoMap φ)) (AddCircle (1:ℝ))))

end SurfaceConcordance.Sum.Glue.Six
