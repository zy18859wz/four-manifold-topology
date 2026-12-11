import SurfaceConcordance.CellCocycle
import SurfaceConcordance.AsphericalInputs
import SurfaceConcordance.InsertSupport

/-! The standard one-vertex polygon. Only the attaching map and its
edge identifications are part of the input, with no extension data. -/
noncomputable section
namespace SurfaceConcordance
open Topology Set Geometric
namespace Cell
abbrev Tile := I × I
def rim (z : Tile) := z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1

structure Polygon {S : Type*} [TopologicalSpace S] (v : S) (g : ℕ) where
  edge : Fin (2*g) → Path v v
  separate : ∀ i j t s, edge i t = edge j s → (i = j ∧ t = s) ∨
    ((t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1))
  tile : C(Tile,S)
  onto : Function.Surjective tile
  identify : ∀ a b, tile a = tile b → a = b ∨ rim a ∧ rim b
  attach : ∀ a, rim a ↔ ∃ i t, tile a = edge i t

abbrev Block := Tile × I
def wall (z : Block) := rim z.1 ∨ z.2 = 0 ∨ z.2 = 1

/-- A closed small cube with interior in the open cell. -/
structure Core where
  j : C(Sphere.Box,Block)
  emb : IsEmbedding j
  inside : ∀ z, ¬ wall (j z)
  opened : IsOpen (j '' (Cube.boundary (Fin 3))ᶜ)

def Core.hole (K : Core) := K.j '' (Cube.boundary (Fin 3))ᶜ
def Core.shell (K : Core) : Set (Block × I) :=
  {z | z.2 = 0 ∨ wall z.1 ∨ z.2 = 1 ∧ z.1 ∉ K.hole}

end Cell
open Cell

/-- Classical polygonal form of a closed orientable surface. -/
axiom External.surface_polygon {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S] [ConnectedSpace S]
    (v : S) (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus v g) :
    Nonempty (Polygon v g)

/-- The boundary of a four-cube minus a small open subcube in the top
face is a closed PL ball, hence a retract. There is no target-space map. -/
axiom External.punctured_cube_retract :
    ∃ (K : Core) (R : C(Block × I,Block × I)),
      (∀ u, R u ∈ K.shell) ∧ ∀ u ∈ K.shell, R u = u

namespace Cell.Polygon
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S} {g : ℕ}
    (P : Polygon v g)

def skel : Set S := Set.range (fun z : Fin (2*g) × I => P.edge z.1 z.2)

def ontoSkel : C(Fin (2*g) × I,P.skel) :=
  ⟨fun z => ⟨P.edge z.1 z.2,⟨z,rfl⟩⟩,by
    apply Continuous.subtype_mk
    exact continuous_eval.comp
      (((show Continuous P.edge from continuous_of_discreteTopology).comp continuous_fst).prodMk continuous_snd)⟩

theorem ontoSkel_surjective : Function.Surjective P.ontoSkel := by
  rintro ⟨s,u,rfl⟩
  exact ⟨u,rfl⟩

theorem skel_closed [T2Space S] : IsClosed P.skel := by
  exact (isCompact_range (show Continuous fun z : Fin (2*g) × I => P.edge z.1 z.2 from
    P.ontoSkel.continuous.subtype_val)).isClosed

theorem tile_skel (a : Tile) : P.tile a ∈ P.skel ↔ rim a := by
  rw [P.attach]
  exact ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h.symm⟩,fun ⟨i,t,h⟩ => ⟨(i,t),h.symm⟩⟩

variable [T2Space S] {f : C(S,X)} {γ : Path f f}
theorem fill_edges (a : Fill (trace γ v)) (zero : ∀ p : Path v v, Across γ p a a) :
    ∃ T : C(P.skel,C(I × I,X)), ∀ z, Fits γ z.val (T z) := by
  choose L hL using fun i => zero (P.edge i)
  let k : C(Fin (2*g) × I,C(I × I,X)) :=
    ⟨fun z => L z.1 z.2,continuous_eval.comp
      (((show Continuous L from continuous_of_discreteTopology).comp continuous_fst).prodMk continuous_snd)⟩
  have fac : Function.FactorsThrough k P.ontoSkel := by
    rintro ⟨i,t⟩ ⟨j,s⟩ eq
    change L i t = L j s
    rcases P.separate i j t s (congrArg Subtype.val eq) with ⟨rfl,rfl⟩|⟨ht,hs⟩
    · rfl
    rcases ht with rfl|rfl <;> rcases hs with rfl|rfl <;> simp
  have q : IsQuotientMap P.ontoSkel :=
    IsQuotientMap.of_surjective_continuous P.ontoSkel_surjective P.ontoSkel.continuous
  refine ⟨q.lift k fac,fun z => ?_⟩
  obtain ⟨u,rfl⟩ := P.ontoSkel_surjective z
  rw [show q.lift k fac (P.ontoSkel u) = k u from DFunLike.congr_fun (q.lift_comp k fac) u]
  exact hL u.1 u.2
end Cell.Polygon
end SurfaceConcordance
