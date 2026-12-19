module

public import Niu

@[expose] public section
noncomputable section
namespace Niu

open CategoryTheory AlgebraicTopology

/-- Integral singular homology in real dimension four. -/
def integralH4 : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 4).obj (ModuleCat.of ℤ ℤ)

/-- We specify a global fundamental class by identifying it with 1. -/
abbrev Orientation (M : Type) [TopologicalSpace M] :=
  (integralH4.obj (TopCat.of M) ≃+ ℤ)

variable {M : Type} [TopologicalSpace M]

def asMap (f : M ≃ₜ M) : C(M,M) := ⟨f, f.continuous⟩

def onH4 (f : M ≃ₜ M) := integralH4.map (TopCat.ofHom (asMap f))

theorem onH4_one : onH4 (1 : M ≃ₜ M) = 𝟙 _ :=
  integralH4.map_id _

theorem onH4_mul (f g : M ≃ₜ M) : onH4 (f * g) = onH4 g ≫ onH4 f :=
  integralH4.map_comp (TopCat.ofHom (asMap g)) (TopCat.ofHom (asMap f))

theorem onH4_homotopic {f g : M ≃ₜ M} (h : (asMap f).Homotopic (asMap g)) :
    onH4 f = onH4 g := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (asMap f)) (g := TopCat.ofHom (asMap g)) H (ModuleCat.of.{0} ℤ ℤ) 4

/-- Preservation of the oriented integral class on a closed connected manifold. -/
def positive (o : Orientation M) : Subgroup (M ≃ₜ M) where
  carrier := {f | ∀ x, o (onH4 f x) = o x}
  one_mem' := by
    intro x
    rw [onH4_one]
    rfl
  mul_mem' {f g} hf hg := by
    intro x
    rw [onH4_mul]
    exact (hf (onH4 g x)).trans (hg x)
  inv_mem' {f} hf := by
    intro x
    have h := hf (onH4 f⁻¹ x)
    have e : onH4 f⁻¹ ≫ onH4 f = 𝟙 _ := by rw [← onH4_mul, mul_inv_cancel, onH4_one]
    exact h.symm.trans (congrArg (fun k => o (k x)) e)

theorem positive_of_homotopy (o : Orientation M) {f : M ≃ₜ M}
    (h : (asMap 1).Homotopic (asMap f)) : f ∈ positive o := by
  intro x
  rw [← onH4_homotopic h, onH4_one]
  rfl

end Niu
