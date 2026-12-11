import SurfaceConcordance.InsertPush
import SurfaceConcordance.ProductStatement

/-! The ordinary based sphere invariant, at individual group elements only,
and its proved transfer to arbitrary double cosets. -/
noncomputable section
namespace SurfaceConcordance
open Geometric CircleCount Topology
open scoped Manifold ContDiff
namespace Sphere

/-- A marked 3-sphere with the actual quotient parametrization I³/∂I³.
A continuous surjection from a compact cube to a Hausdorff space is quotient. -/
structure Chart (T : Type) [TopologicalSpace T] where
  pole : T
  param : C(Box,T)
  onto : Function.Surjective param
  boundary : ∀ z, param z = pole ↔ z ∈ Cube.boundary (Fin 3)
  interior : Set.InjOn param (Cube.boundary (Fin 3))ᶜ

variable {X : Type*} [TopologicalSpace X] {T : Type} [TopologicalSpace T]
  (c : Chart T) (a : C(T,X))

def cubeLoop : GenLoop (Fin 3) X (a c.pole) :=
  ⟨a.comp c.param,fun z hz => congrArg a ((c.boundary z).mpr hz)⟩

/-- A specified based class at the beginning of the access path. -/
def Represents {x : X} (ν : Path x (a c.pole)) (α : PiThree X x) : Prop :=
  ∃ g : GenLoop (Fin 3) X x, Additive.ofMul ⟦g⟧ = α ∧ movingBoundary ν g (cubeLoop c a)

variable [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 3) T]
/-- Regular immersed maps in the five-dimensional formulation of μ₃. -/
def Ordinary (b : C(T,X × I)) : Prop :=
  ContMDiff (𝓡 3) (cyl 4) ∞ b ∧
  (∀ z, 0 < (b z).2 ∧ (b z).2 < 1) ∧
  (∀ z, Function.Injective (mfderiv (𝓡 3) (cyl 4) b z)) ∧
  (∀ z : OrderedDouble b, NormalSurjective ((𝓡 3).prod (𝓡 3)) (cyl 4)
    (b ∘ Prod.fst) (b ∘ Prod.snd) z.val) ∧
  (∀ x y z, b x = b y → b x = b z → x = y ∨ x = z ∨ y = z)
end Sphere
open Sphere

/-- Category B. Schneiderman–Teichner, Lemma 4.1 and §4.D, and
Klug–Miller, Proposition 4.3. The codomain is extended by zero on all
non-involutions. This input has no subgroup, track, cover or insertion. -/
axiom External.ordinary_sphere_mu {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 4) ∞ X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (o : OrientedAtlas 4 X) (x : X) :
    ∃ μ : PiThree X x →+ (FundamentalGroup X x →₀ ZMod 2),
      ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] [IsManifold (𝓡 3) ∞ T]
        [CompactSpace T] [T2Space T] [SecondCountableTopology T] [SimplyConnectedSpace T]
        (c : Sphere.Chart T) (a : C(T,X)) (ν : Path x (a c.pole))
        (b : C(T,X × I)) (ha : ∀ z, a z = (b z).1)
        (α : PiThree X x) (_ : Represents c a ν α) (_ : Ordinary b) [Finite (Raw b)],
        μ α = rawSum a c.pole ν b ha

namespace Sphere
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 4) ∞ X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (o : OrientedAtlas 4 X) (p : C(E,X)) (v : E)

/-- Push the ordinary sphere homomorphism to the double cosets of the
chosen image subgroup, killing those elements now in that subgroup. -/
def mH : PiThree X (p v) →+ ObstructionVector (pointedSubgroup p v) :=
  (transfer (pointedSubgroup p v)).comp (External.ordinary_sphere_mu o (p v)).choose

theorem mH_zero (D : Coordinate (pointedSubgroup p v))
    (no : ∀ g, label (pointedSubgroup p v) g = D.val → orderOf g ≠ 2) (α : PiThree X (p v)) :
    mH o p v α D = 0 :=
  transfer_zero _ D no _

variable [PathConnectedSpace E] (hp : IsCoveringMap (p : E → X))
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] [IsManifold (𝓡 3) ∞ T]
    [CompactSpace T] [T2Space T] [SecondCountableTopology T] [SimplyConnectedSpace T]
    (c : Sphere.Chart T) (b : C(T,X × I)) (L : C(T,E)) (lift : ∀ z, p (L z) = (b z).1)
    (γ : Path v (L c.pole)) (α : PiThree X (p v))

include hp in
theorem mH_eq (rep : Represents c (p.comp L) (γ.map p.continuous) α)
    (ord : Ordinary b) [Finite (Raw b)] :
    letI := finite_sphere_count _ (SpatialCount.mapLabel p v b L lift)
    mH o p v α = genericVector (SpatialCount.mapLabel p v b L lift) := by
  let _ := chart_locallyPathConnected (M:=X) (𝓡 4)
  unfold mH
  rw [AddMonoidHom.comp_apply,(External.ordinary_sphere_mu o (p v)).choose_spec c
    (p.comp L) (γ.map p.continuous) b lift α rep ord]
  exact transfer_raw c.pole b p v L lift γ hp

end Sphere
end SurfaceConcordance
