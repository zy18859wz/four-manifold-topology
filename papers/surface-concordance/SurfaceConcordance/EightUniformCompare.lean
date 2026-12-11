import SurfaceConcordance.EightUniformPresentation
import SurfaceConcordance.EightUniformWhisker

/-! The pullback character is exactly the free-product extension of the
old character on the actual reassociation used for a given pair. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
open GraphBuild.Cyclic Band.Family CategoryTheory
variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    [T2Space Z] [∀ i,T2Space (P i)] {z : Z} {w : W} {p : ∀ i,P i}
    {L : Subgroup (FundamentalGroup W w)} (M : Decomposition W w Z z P p L)

theorem factor_character {c : C(W,Z)}
    (old : (c.comp (Sum.inclusion M.old.U)).Homotopic M.fillOld.j)
    (side : ∀ i,∃ y : Z,(c.comp (Sum.inclusion (M.side i).U)).Homotopic (ContinuousMap.const _ y))
    (χ : FundamentalGroup Z z →* Bit) (a : Path z (c w)) :
    (χ.comp (surfaceHom c w a)).comp M.fillOld.into = χ ∧
      ∀ i,(χ.comp (surfaceHom c w a)).comp (M.fillSide i).into = 1 := by
  constructor
  · apply MonoidHom.ext
    intro g
    obtain ⟨h,rfl⟩ := M.fillOld.fillEquiv.surjective g
    rw [MonoidHom.comp_apply,M.fillOld.into_apply]
    have eq := whiskered_composite χ c (Sum.inclusion M.old.U) a (s:=M.old.v) M.old.access
    rw [homotopic_character χ old _ M.fillOld.access] at eq
    exact DFunLike.congr_fun eq h
  · intro i
    apply MonoidHom.ext
    intro g
    obtain ⟨h,rfl⟩ := (M.fillSide i).fillEquiv.surjective g
    rw [MonoidHom.comp_apply,(M.fillSide i).into_apply]
    obtain ⟨t,ht⟩ := side i
    have eq := whiskered_composite χ c (Sum.inclusion (M.side i).U) a
      (s:=(M.side i).v) (M.side i).access
    rw [trivial_constant χ ht] at eq
    exact DFunLike.congr_fun eq h

theorem unique_extension {χ : FundamentalGroup Z z →* Bit}
    {ψ θ : FundamentalGroup W w →* Bit} (a : ψ.comp M.fillOld.into = χ)
    (b : ∀ i,ψ.comp (M.fillSide i).into = 1) (e : θ.comp M.fillOld.into = χ)
    (f : ∀ i,θ.comp (M.fillSide i).into = 1) : ψ = θ := by
  apply (M.filled_universal Bit (fun i => ψ.comp (M.into i))).unique
  · exact fun _ _ => rfl
  · rintro (_|i) g
    · exact DFunLike.congr_fun (e.trans a.symm) g
    · exact DFunLike.congr_fun ((f i).trans (b i).symm) g

/-- In particular this holds for the character returned by Six.extend
or the character in any ExtendsProduct over this same decomposition. -/
theorem agreement {c d : C(W,Z)} (hom : c.Homotopic d)
    (old : (d.comp (Sum.inclusion M.old.U)).Homotopic M.fillOld.j)
    (side : ∀ i,∃ y : Z,(d.comp (Sum.inclusion (M.side i).U)).Homotopic (ContinuousMap.const _ y))
    {χ : FundamentalGroup Z z →* Bit} (a : Path z (c w))
    {ψ : FundamentalGroup W w →* Bit} (base : ψ.comp M.fillOld.into = χ)
    (extra : ∀ i,ψ.comp (M.fillSide i).into = 1) :
    ψ = χ.comp (surfaceHom c w a) := by
  obtain ⟨H⟩ := hom
  let b := a.trans (H.evalAt w)
  rw [homotopic_character χ ⟨H⟩ a b]
  obtain ⟨left,right⟩ := factor_character M old side χ b
  exact unique_extension M base extra left right

end SurfaceConcordance.Sum.Glue.Six.History
