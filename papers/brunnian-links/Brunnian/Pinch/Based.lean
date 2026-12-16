module

public import Brunnian.Pinch.Model

/-!
# Mapping a loop with its basing path

When the basing path collapses to the wedge point, only the image
of the middle loop contributes. A continuous reparametrization fixing
both endpoints preserves its class.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {b x : X} {y : Y}

theorem map_loop (f : C(X,Y)) (h : f b = y) (p : Path b b) :
    FundamentalGroup.mapOfEq f h (loopClass p) =
      loopClass ((p.map f.continuous).cast h.symm h.symm) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

theorem map_whisker (f : C(X,Y)) (h : f b = y)
    (β : Path b x) (γ : Path x x) (δ : Path y y)
    (s : I → I) (hs : Continuous s) (h0 : s 0 = 0) (h1 : s 1 = 1)
    (hβ : ∀ t, f (β t) = y) (hγ : ∀ t, f (γ t) = δ (s t)) :
    FundamentalGroup.mapOfEq f h (loopClass ((β.trans γ).trans β.symm)) = loopClass δ := by
  have hx : f x = y := by simpa only [β.target] using hβ 1
  have eb : (β.map f.continuous).cast h.symm hx.symm = Path.refl y :=
    Path.ext (funext hβ)
  have eg : (γ.map f.continuous).cast hx.symm hx.symm = δ.reparam s hs h0 h1 :=
    Path.ext (funext hγ)
  rw [map_loop, Path.map_trans, Path.map_trans, ← Path.map_symm,
    Path.cast_trans _ _ h.symm hx.symm h.symm, Path.cast_trans _ _ h.symm hx.symm hx.symm,
    Path.cast_symm, eb, eg]
  apply congrArg FundamentalGroup.fromPath
  apply Path.Homotopic.Quotient.eq.mpr
  exact (Path.Homotopic.trans_refl _).trans ((Path.Homotopic.refl_trans _).trans
    (Path.Homotopic.symm ⟨Path.Homotopy.reparam δ s hs h0 h1⟩))

end Brunnian.Pinch
