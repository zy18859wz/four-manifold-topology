import SurfaceConcordance.GluePositive
import SurfaceConcordance.Theorem61
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Move a parametrized disk off a finite union of embedded closed surfaces.
The surfaces need not be disjoint, and may have different domains. -/
noncomputable section
namespace SurfaceConcordance
open Sum.Glue SmoothInterior Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Relative transversality for paths, in the codimension ≥ 2 case.
Apply it to the submanifold obtained by restricting to the given open set. -/
axiom External.path_avoidance {m n : ℕ} (hn : m + 1 < n) {S M : Type*}
    [TopologicalSpace S] [ChartedSpace (Euc m) S] [IsManifold (𝓡 m) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (e : C(S,M)) (he : Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 n) ∞ e)
    (U : Set M) (op : IsOpen U) (conn : IsPathConnected U) :
    IsPathConnected (U \ range e)

/-- The smooth disk theorem on a connected open subset of the interior,
extended by the identity using compact support. Hirsch, Differential Topology,
Chapter 8, Theorem 3.1. See also Palais (1960), Theorem B and Corollary 1.
The terminal equality is parametrized. -/
axiom External.palais_cells {n : ℕ} (hn : 1 ≤ n) {X H : Type*}
    [TopologicalSpace X] [TopologicalSpace H] [T2Space X] [SecondCountableTopology X]
    (J : ModelWithCorners ℝ (Euc n) H) [ChartedSpace H X] [IsManifold J ∞ X]
    (U : Set (space J X)) (op : IsOpen U) (conn : IsPathConnected U) :
    letI := euclidean J X
    letI := manifold J X
    letI : ChartedSpace (Euc n) (J.interior X) := euclidean J X
    letI : IsManifold (𝓡 n) ∞ (J.interior X) := manifold J X
    ∀ (o : OrientedAtlas n (space J X)) (e₀ e₁ : C(UnitDisk n,space J X)),
    Positive o e₀ → Positive o e₁ → range e₀ ⊆ U → range e₁ ⊆ U →
    ∃ (Φ : I → Diffeomorph J J X X ∞) (K : Set X), IsCompact K ∧
      K ⊆ (SmoothInterior.inclusion J X) '' U ∧
      ContMDiff ((𝓡∂ 1).prod J) J ∞ (fun p : I × X => Φ p.1 p.2) ∧
      (∀ x,Φ 0 x = x) ∧ (∀ y,Φ 1 (e₀ y).val = (e₁ y).val) ∧
      ∀ t x, x ∉ K → Φ t x = x

namespace Sum.Glue
open SmoothInterior
variable {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H X]
    [IsManifold J ∞ X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
    (s : ∀ i, C(S i,space J X)) (es : ∀ i,InteriorEmbedding J (s i))

include es in
theorem surface_complement : IsOpen (⋃ i,range (s i))ᶜ ∧
    IsPathConnected (⋃ i,range (s i))ᶜ := by
  letI := euclidean J X
  letI := manifold J X
  letI : ChartedSpace (Euc 4) (J.interior X) := euclidean J X
  letI : IsManifold (𝓡 4) ∞ (J.interior X) := manifold J X
  letI := interiorConnected (W:=X) J
  letI : ConnectedSpace (J.interior X) := interiorConnected (W:=X) J
  letI := chart_pathConnected (M:=space J X) (𝓡 4)
  letI := Fintype.ofFinite ι
  suffices ∀ a : Finset ι, IsOpen (⋃ i ∈ a, range (s i))ᶜ ∧
      IsPathConnected (⋃ i ∈ a, range (s i))ᶜ by simpa using this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => simpa using (And.intro (isOpen_univ (X:=space J X))
      (isPathConnected_univ (X:=space J X)))
  | @insert i a _ ih =>
    have eq : (⋃ j ∈ insert i a,range (s j))ᶜ =
        (⋃ j ∈ a,range (s j))ᶜ \ range (s i) := by
      ext x
      simp [not_or,and_comm]
    rw [eq]
    exact ⟨ih.1.sdiff (isCompact_range (s i).continuous).isClosed,
      External.path_avoidance (m:=2) (n:=4) (by decide) (s i) (es i) _ ih.1 ih.2⟩

abbrev PositiveInterior (o : InteriorOrientation J X) (e : C(UnitDisk 4,space J X)) :=
  letI := euclidean J X
  letI := manifold J X
  letI : ChartedSpace (Euc 4) (J.interior X) := euclidean J X
  letI : IsManifold (𝓡 4) ∞ (J.interior X) := manifold J X
  Positive o e

/-- A smooth ambient isotopy witnessing the parametrized conclusion of 7.2.
The open set fixed throughout contains both the surfaces and the boundary. -/
def Moves (K : Set (space J X)) (e₀ e₁ : C(UnitDisk 4,space J X))
    (Φ : I → Diffeomorph J J X X ∞) :=
  ContMDiff ((𝓡∂ 1).prod J) J ∞ (fun p : I × X => Φ p.1 p.2) ∧
  (∀ x,Φ 0 x = x) ∧ (∀ y,Φ 1 (e₀ y).val = (e₁ y).val) ∧
  ∃ V : Set X, IsOpen V ∧ IsCompact Vᶜ ∧
    ((SmoothInterior.inclusion J X) '' K ∪ (J.interior X)ᶜ) ⊆ V ∧
    ∀ t x, x ∈ V → Φ t x = x

include es in
theorem lemma_7_2 (o : InteriorOrientation J X)
    (e₀ e₁ : C(UnitDisk 4,space J X)) (h₀ : PositiveInterior J o e₀)
    (h₁ : PositiveInterior J o e₁) (d₀ : Disjoint (range e₀) (⋃ i, range (s i)))
    (d₁ : Disjoint (range e₁) (⋃ i, range (s i))) :
    ∃ Φ, Moves J (⋃ i,range (s i)) e₀ e₁ Φ := by
  have h := surface_complement J s es
  obtain ⟨Φ,K,ck,hk,sm,b,t,fix⟩ :=
    External.palais_cells (n:=4) (by decide) J _ h.1 h.2 o e₀ e₁ h₀ h₁
      (disjoint_left.mp d₀) (disjoint_left.mp d₁)
  refine ⟨Φ,sm,b,t,Kᶜ,ck.isClosed.isOpen_compl,by simpa,?_,fix⟩
  intro x hx hK
  obtain ⟨z,hz,rfl⟩ := hk hK
  rcases hx with ⟨y,hy,eq⟩ | outside
  · have : y = z := Subtype.ext eq
    exact hz (this ▸ hy)
  · exact outside z.property

end Sum.Glue
end SurfaceConcordance
