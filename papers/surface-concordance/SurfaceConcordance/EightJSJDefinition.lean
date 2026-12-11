import SurfaceConcordance.EightJSJAnnulus

/-! Fibered solid tori, arbitrary cutting systems and JSJ minimality.
The competitor can have any finite number of nonseparating or separating
tori, any incidence graph, and Seifert pieces with non-orientable bases. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

/-- In a solid torus the slope-(k,n) circle orbits. -/
def ModelFiber (n k : ℕ) (z w : Disk × Cycle) : Prop :=
  ∃ t : ℝ, w.2 = z.2 + (((n:ℝ)*t : ℝ) : Cycle) ∧
    w.1.val = Complex.exp (Complex.I * ((2 * Real.pi * (k:ℝ) * t : ℝ) : ℂ)) * z.1.val

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A saturated, fiber-preserving, closed solid torus neighbourhood.
For an exceptional fiber require the given orbit to be the core.
At a boundary point use a regular product with the point allowed on
the boundary of the meridional disk. -/
def FiberAt (R : Setoid X) (x : X) (n : ℕ) : Prop :=
  0 < n ∧ ∃ (k : ℕ) (f : C(Disk × Cycle,X)), n.Coprime k ∧
    IsClosedEmbedding f ∧ x ∈ interior (range f) ∧
    (n ≠ 1 → ∃ z : Disk × Cycle, z.1.val = 0 ∧ f z = x) ∧
    (∀ z y, R.r (f z) y → y ∈ range f) ∧
    ∀ z w, R.r (f z) (f w) ↔ ModelFiber n k z w

def Seifert (R : Setoid X) : Prop := ∀ x, ∃ n,FiberAt R x n

/-- AFW §1.6, map formulation, relative to the *whole* boundary. -/
def Atoroidal (B : Set X) : Prop :=
  ∀ t : C(Tor,X), (∀ z, Function.Injective (FundamentalGroup.map t z)) →
    ∃ u : C(Tor,X), ContinuousMap.Homotopic t u ∧ range u ⊆ B

/-- Every component is atoroidal or Seifert. Components are given by
compact connected open-and-closed images; no restrictions on the graph. -/
def GoodPieces (B : Set Y) : Prop :=
  ∀ y : Y, ∃ Z : Type, ∃ t : TopologicalSpace Z, letI := t
    ConnectedSpace Z ∧ ∃ e : C(Z,Y), IsClosedEmbedding e ∧ IsOpen (range e) ∧
      y ∈ range e ∧ (Atoroidal (e ⁻¹' B) ∨ ∃ R : Setoid Z, Seifert R)

variable {ι : Type}
def IncompressibleSystem (t : ι → C(Tor,X)) : Prop :=
  Pairwise (fun i j => Disjoint (range (t i)) (range (t j))) ∧
    ∀ i, IsClosedEmbedding (t i) ∧ ∀ z, Function.Injective (FundamentalGroup.map (t i) z)

abbrev Side (left : Bool) := ↥{r : I | if left then r.val ≤ 1/2 else 1/2 ≤ r.val}

def sideMid (left : Bool) : Side left := ⟨Concat.mid,by cases left <;> simp only [mem_setOf_eq, Bool.false_eq_true, ↓reduceIte] <;> exact le_refl (1/2:ℝ)⟩

/-- For each cut, the two half-collars lift continuously, and there are
precisely two preimages at the seam. The map is one-to-one elsewhere.
Compactness and Hausdorffness force the topology of the genuine cut. -/
def CutOpen (t : ι → C(Tor,X)) (p : C(Y,X)) : Prop :=
  Function.Surjective p ∧ Set.InjOn p (p ⁻¹' (⋃ i, range (t i))ᶜ) ∧
  ∀ i, ∃ (b : C(I × Tor,X)) (l : C(Side true × Tor,Y)) (r : C(Side false × Tor,Y)),
    IsClosedEmbedding b ∧ (∀ z,b (Concat.mid,z) = t i z) ∧
    (∀ s z,p (l (s,z)) = b (s.val,z)) ∧ (∀ s z,p (r (s,z)) = b (s.val,z)) ∧
    (∀ z,l (sideMid true,z) ≠ r (sideMid false,z)) ∧
    ∀ z y,p y = t i z → y = l (sideMid true,z) ∨ y = r (sideMid false,z)

def Admissible (t : ι → C(Tor,X)) : Prop :=
  IncompressibleSystem t ∧ ∃ Y : Type, ∃ s : TopologicalSpace Y, letI := s
    CompactSpace Y ∧ T2Space Y ∧ ∃ p : C(Y,X), CutOpen t p ∧
      GoodPieces (p ⁻¹' ⋃ i, range (t i))

/-- Global minimum, also allowing empty competing systems. -/
def IsJSJ [Fintype ι] (t : ι → C(Tor,X)) : Prop :=
  Admissible t ∧ ∀ (J : Type) [Fintype J] (u : J → C(Tor,X)),
    Admissible u → Fintype.card ι ≤ Fintype.card J

end SurfaceConcordance.GraphBuild.Cut
