import EmbeddedSurfaces.Topology.GluingCoordinates
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Traversal-order peripheral homomorphisms in a circle times a space. -/
noncomputable section
namespace EmbeddedSurfaces.RimIncidence
open OAI.AlgebraicTopology.VanKampen CategoryTheory
open scoped Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Apply a continuous map to based loops, using traversal order. -/
def onLoops (f : C(X,Y)) (x : X) : Loops X x →* Loops Y (f x) :=
  (FundamentalGroup.map f x).op

@[simp] theorem onLoops_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (a : Loops X x) :
    onLoops (g.comp f) x a = onLoops g (f x) (onLoops f x a) := by
  -- Functoriality of mapping loop classes is independent of their representatives.
  apply MulOpposite.unop_injective
  apply End.ext
  exact Path.Homotopic.Quotient.map_comp

/-- A homotopy equivalence induces a bijection by its actual forward map. -/
def loopEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) : Loops X x ≃* Loops Y (e x) := by
  let ordinary : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
    MulEquiv.ofBijective (FundamentalGroup.map e.toFun x)
    (let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
     ⟨fun _ _ h => End.ext ((E.fullyFaithfulFunctor.map_bijective _ _).1 (congrArg End.asHom h)),
      fun q => by
        obtain ⟨p,h⟩ := (E.fullyFaithfulFunctor.map_bijective _ _).2 q.asHom
        exact ⟨.of p, End.ext h⟩⟩)
  exact ordinary.op

/-- Project a product loop onto its two coordinates. -/
def product (x : X) (y : Y) : Loops (X × Y) (x,y) ≃* Loops X x × Loops Y y where
  toFun g := (onLoops (ContinuousMap.fst : C(X × Y, X)) _ g, onLoops (ContinuousMap.snd : C(X × Y, Y)) _ g)
  invFun p := toLoop (Path.Homotopic.prod (toPathClass p.1) (toPathClass p.2))
  left_inv g := by
    apply MulOpposite.unop_injective
    apply End.ext
    exact Path.Homotopic.prod_projLeft_projRight (toPathClass g)
  right_inv p := by
    apply Prod.ext <;> apply MulOpposite.unop_injective <;> apply End.ext
    · exact Path.Homotopic.projLeft_prod _ _
    · exact Path.Homotopic.projRight_prod _ _
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

abbrev Zc := Multiplicative ℤ
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Parameterize the complex circle in its positive (counterclockwise) direction. -/
def angleEquiv : AddCircle (1:ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

/-- Positive winding, in the same traversal convention used by van Kampen. -/
def winding (x : Circle) : Loops Circle x ≃* Zc :=
  (loopEquiv angleEquiv.symm.toHomotopyEquiv x).trans
    ((AddCircle.windingNumberIso _).op.trans MulOpposite.opMulEquiv.symm)

/-- The side group with the slice group first and external circle second. -/
def side (x : Circle) (y : Y) : Loops (Circle × Y) (x,y) ≃* Loops Y y × Zc :=
  (product x y).trans ((MulEquiv.prodComm).trans ((MulEquiv.refl _).prodCongr (winding x)))

/-- The product annulus is ordered by positive normal meridian first, external
circle second, even though the circle is the first coordinate of the space. -/
def edge (x y : Circle) : Loops (Circle × Circle) (x,y) ≃* Zc × Zc :=
  (side x y).trans ((winding y).prodCongr (MulEquiv.refl _))

/-- Loop represented by one positive turn on a chosen meridian. -/
def meridian (m : C(Circle,Y)) (y : Circle) : Loops Y (m y) :=
  onLoops m y ((winding y).symm (.ofAdd 1))

theorem product_inclusion (m : C(Circle,Y)) (x y : Circle) (g : Loops (Circle × Circle) (x,y)) :
    side x (m y) (onLoops ((ContinuousMap.id Circle).prodMap m) (x,y) g) =
      RimSurgery.knotEdge (meridian m y) (edge x y g) := by
  have h (a : Loops Circle y) : onLoops m y a = meridian m y ^ ((winding y) a).toAdd := by
    rw [meridian, ← map_zpow]
    apply congrArg
    apply (winding y).injective
    simp only [map_zpow, MulEquiv.apply_symm_apply]
    exact (MonoidHom.apply_mint Zc (MonoidHom.id Zc) ((winding y) a))
  apply Prod.ext
  · change onLoops (ContinuousMap.snd : C(Circle × Y, Y)) _ (onLoops ((ContinuousMap.id Circle).prodMap m) (x,y) g) =
      meridian m y ^ ((winding y) (onLoops (ContinuousMap.snd : C(Circle × Circle, Circle)) _ g)).toAdd
    refine (onLoops_comp _ _ _ _).symm.trans ?_
    exact (onLoops_comp (ContinuousMap.snd : C(Circle × Circle, Circle)) m (x,y) g).trans (h _)
  · change winding x (onLoops (ContinuousMap.fst : C(Circle × Y, Circle)) _ (onLoops ((ContinuousMap.id Circle).prodMap m) (x,y) g)) =
      winding x (onLoops (ContinuousMap.fst : C(Circle × Circle, Circle)) _ g)
    rw [← onLoops_comp]
    rfl

end EmbeddedSurfaces.RimIncidence
