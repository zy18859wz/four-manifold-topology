import SurfaceConcordance.PiAction
import SurfaceConcordance.AsphericalInputs
import SurfaceConcordance.ChartConnectivity
import SurfaceConcordance.FreeFactorAction

/-! Open-piece description of an internal connected sum. Retain an open
bicollar at every seam. Each enlarged piece is a summand minus finitely
many marked interior points. No homotopy, homology or module conclusion
is included in this description. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Geometric Set Topology
universe u

def inclusion {X : Type*} [TopologicalSpace X] (U : Set X) : C(U,X) :=
  ⟨Subtype.val,continuous_subtype_val⟩

structure Piece (W : Type u) [TopologicalSpace W] (w : W) where
  U : Set W
  op : IsOpen U
  v : U
  access : Path w v.val
  [connected : PathConnectedSpace U]
  [localPath : LocallyPathConnectedSpace U]
  semi : SemilocallySimplyConnected U
attribute [instance] Piece.connected Piece.localPath

variable {W : Type u} [TopologicalSpace W] {w : W}

def Piece.hom (A : Piece W w) := surfaceHom (inclusion A.U) A.v A.access
def Piece.K (A : Piece W w) := A.hom.range

def SphericalNeck (T : Type u) [TopologicalSpace T] : Prop :=
  Nonempty (T ≃ₜ (Metric.sphere (0 : Euc 4) 1 × ℝ))

/-- The complement has the specified cardinality and consists entirely of
interior points, each with a Euclidean neighbourhood. -/
structure Fill (A : Piece W w) (X : Type u) [TopologicalSpace X] (x : X) (n : ℕ) where
  j : C(A.U,X)
  emb : IsOpenEmbedding j
  access : Path x (j A.v)
  omitted : (Set.range j)ᶜ.Finite
  count : (Set.range j)ᶜ.ncard = n
  interior : ∀ y ∉ Set.range j, ∃ T : Set X, IsOpen T ∧ y ∈ T ∧ Nonempty (T ≃ₜ Euc 4)

def AccessVia (A B : Piece W w) : Prop :=
  ∃ (r : Path A.v.val B.v.val), (∀ t, r t ∈ A.U) ∧ B.access = A.access.trans r

/-- Actual open cover of W by punctured copies of Z and Pᵢ. The path to
the original piece gives the specified old subgroup. The new basepoints
lie in their necks and the new paths come through the original piece. -/
structure Decomposition (W : Type u) [TopologicalSpace W] (w : W)
    (Z : Type u) [TopologicalSpace Z] (z : Z) {k : ℕ}
    (P : Fin k → Type u) [∀ i, TopologicalSpace (P i)] (p : ∀ i, P i)
    (Old : Subgroup (FundamentalGroup W w)) where
  old : Piece W w
  side : Fin k → Piece W w
  cover : old.U ∪ (⋃ i, (side i).U) = univ
  separate : Pairwise fun i j => Disjoint (side i).U (side j).U
  paths : ∀ i, AccessVia old (side i)
  neck : ∀ i, SphericalNeck ↥(old.U ∩ (side i).U)
  fillOld : Fill old Z z k
  fillSide : ∀ i, Fill (side i) (P i) (p i) 1
  marked : old.K = Old

end SurfaceConcordance.Sum
