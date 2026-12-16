module

public import Brunnian.Geometry.Fundamental
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Ordered products of based arcs

Mathlib uses the endomorphism convention for the fundamental group,
so a product acts from right to left. To read a sequence of crossings
left to right we take the class of the reverse traversal of each arc.
The common whiskers cancel at every subdivision point.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open CategoryTheory Function Set

/-- A choice of whiskers, one for every point of the manifold. -/
abbrev Basings (X : Four) := ∀ x : X.pts, FundamentalGroupoid.mk x ≅ X.obj

def segment (a b : ℝ) : Path a b where
  toFun t := (1-t.val)*a + t.val*b
  source' := by simp
  target' := by simp
  continuous_toFun := by fun_prop

variable {X : Four} (δ : Basings X)

def basedPath {x y : X.pts} (p : Path x y) : X.π :=
  End.of ((δ x).inv ≫ (Path.Homotopic.Quotient.mk p :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) ≫ (δ y).hom)

theorem basedPath_eq {x y z w : X.pts} (p : Path x y) (q : Path z w)
    (h : ∀ t, p t = q t) : basedPath δ p = basedPath δ q := by
  have ex : x = z := by simpa using h 0
  have ey : y = w := by simpa using h 1
  subst z w
  exact congrArg (basedPath δ) (Path.ext (funext h))

theorem basedPath_mul {x y z : X.pts} (p : Path x y) (q : Path y z) :
    basedPath δ (p.trans q) = basedPath δ q * basedPath δ p := by
  apply End.ext
  let u : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk p
  let v : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z :=
    Path.Homotopic.Quotient.mk q
  change (δ x).inv ≫ (u ≫ v) ≫ (δ z).hom =
    ((δ x).inv ≫ u ≫ (δ y).hom) ≫ (δ y).inv ≫ v ≫ (δ z).hom
  simp

theorem basedPath_homotopic {x y : X.pts} {p q : Path x y} (h : p.Homotopic q) :
    basedPath δ p = basedPath δ q :=
  congrArg (fun r : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y =>
    End.of ((δ x).inv ≫ r ≫ (δ y).hom)) (Path.Homotopic.Quotient.eq.mpr h)

/-- The class of the arc of γ from b back to a, based at X.base. -/
def arc (γ : C(ℝ,X.pts)) (a b : ℝ) : X.π :=
  basedPath δ ((segment b a).map γ.continuous)

theorem split_arc (γ : C(ℝ,X.pts)) (a b c : ℝ) :
    arc δ γ a c = arc δ γ a b * arc δ γ b c := by
  have h := SimplyConnectedSpace.paths_homotopic (segment c a)
    ((segment c b).trans (segment b a))
  have e := basedPath_homotopic δ (h.map γ)
  rw [Path.map_trans,basedPath_mul] at e
  exact e

end Brunnian.Bing
