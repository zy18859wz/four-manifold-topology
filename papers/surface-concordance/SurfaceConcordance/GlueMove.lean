import SurfaceConcordance.GlueDim

/-! Move a prescribed ball away from the images of finitely many smooth
homotopies and auxiliary surfaces. Only the protected surfaces must miss
the original ball. The auxiliary ones can intersect the original ball. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


theorem avoid_finite {Y ι : Type*} [TopologicalSpace Y] [Finite ι]
    (F : ι → Set Y) (cl : ∀ i, IsClosed (F i))
    (thin : ∀ i, ∀ V, IsOpen V → V.Nonempty → (V \ F i).Nonempty)
    (U : Set Y) (op : IsOpen U) (ne : U.Nonempty) :
    IsOpen (U \ ⋃ i,F i) ∧ (U \ ⋃ i,F i).Nonempty := by
  letI := Fintype.ofFinite ι
  suffices ∀ a : Finset ι, IsOpen (U \ ⋃ i ∈ a,F i) ∧ (U \ ⋃ i ∈ a,F i).Nonempty by
    simpa using this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => simpa using And.intro op ne
  | @insert i a _ ih =>
    have eq : (U \ ⋃ j ∈ insert i a,F j) = (U \ ⋃ j ∈ a,F j) \ F i := by
      ext x
      simp [and_assoc,and_left_comm,and_comm]
    rw [eq]
    exact ⟨ih.1.sdiff (cl i),thin i _ ih.1 ih.2⟩

open SmoothInterior
variable {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H X]
    [IsManifold J ∞ X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
    (s : ∀ i, C(S i,space J X)) (es : ∀ i,InteriorEmbedding J (s i))

variable {κ : Type*} [Finite κ] {T : κ → Type*} [∀ i,TopologicalSpace (T i)]
    [∀ i,ChartedSpace (Euc 2) (T i)] [∀ i,IsManifold (𝓡 2) ∞ (T i)]
    [∀ i,CompactSpace (T i)]

abbrev SmoothTrace (i : κ) (a : C(T i × I,space J X)) :=
  letI := euclidean J X
  letI : ChartedSpace (Euc 4) (J.interior X) := euclidean J X
  ContMDiff (cyl 2) (𝓡 4) ∞ a

/-- Any compact smooth trace, including one that passes through
self-intersections, has image with dense complement. -/
theorem avoid_traces (a : ∀ i, C(T i × I,space J X)) (sm : ∀ i,SmoothTrace J i (a i))
    (U : Set (space J X)) (op : IsOpen U) (ne : U.Nonempty) :
    IsOpen (U \ ⋃ i,range (a i)) ∧ (U \ ⋃ i,range (a i)).Nonempty := by
  letI := euclidean J X
  letI := manifold J X
  letI : ChartedSpace (Euc 4) (J.interior X) := euclidean J X
  letI : IsManifold (𝓡 4) ∞ (J.interior X) := manifold J X
  refine avoid_finite _ (fun i => (isCompact_range (a i).continuous).isClosed) ?_ U op ne
  intro i
  have smooth : ContMDiff (cyl 2) (𝓡 4) ∞ (a i) := sm i
  exact lower_dimensional_image (cyl 2) (n:=4)
    (by simp [Module.finrank_prod,Euc]) (a i) (smooth.mdifferentiable (by simp))

variable {l : Type*} [Finite l] {D : l → Type*} [∀ i,TopologicalSpace (D i)]
    [∀ i,ChartedSpace (Euc 2) (D i)] [∀ i,IsManifold (𝓡 2) ∞ (D i)]
    [∀ i,CompactSpace (D i)]

abbrev SmoothAux (i : l) (d : C(D i,space J X)) :=
  letI := euclidean J X
  letI : ChartedSpace (Euc 4) (J.interior X) := euclidean J X
  ContMDiff (𝓡 2) (𝓡 4) ∞ d

include es in
theorem move_away (o : InteriorOrientation J X) (e₀ : C(UnitDisk 4,space J X))
    (h₀ : PositiveInterior J o e₀) (d₀ : Disjoint (range e₀) (⋃ i, range (s i)))
    (a : ∀ i, C(T i × I,space J X)) (sm : ∀ i,SmoothTrace J i (a i))
    (d : ∀ i, C(D i,space J X)) (sd : ∀ i,SmoothAux J i (d i)) :
    ∃ (e₁ : C(UnitDisk 4,space J X)) (Φ : I → Diffeomorph J J X X ∞),
      PositiveInterior J o e₁ ∧ Moves J (⋃ i,range (s i)) e₀ e₁ Φ ∧
      Disjoint (range e₁) (⋃ i,range (s i)) ∧ Disjoint (range e₁) (⋃ i,range (a i)) ∧
      Disjoint (range e₁) (⋃ i,range (d i)) := by
  letI := euclidean J X
  letI := manifold J X
  letI : ChartedSpace (Euc 4) (J.interior X) := euclidean J X
  letI : IsManifold (𝓡 4) ∞ (J.interior X) := manifold J X
  obtain ⟨op,conn⟩ := surface_complement J s es
  obtain ⟨op',ne⟩ := avoid_traces J a sm _ op conn.nonempty
  have thin (i) (V : Set (space J X)) (ov : IsOpen V) (nv : V.Nonempty) :
      (V \ range (d i)).Nonempty := by
    have smooth : ContMDiff (𝓡 2) (𝓡 4) ∞ (d i) := sd i
    exact lower_dimensional_image (𝓡 2) (n:=4) (by simp [Euc])
      (d i) (smooth.mdifferentiable (by simp)) V ov nv
  obtain ⟨op'',x,hx⟩ := avoid_finite _ (fun i => (isCompact_range (d i).continuous).isClosed)
    thin _ op' ne
  obtain ⟨e₁,pos,_,sub⟩ := positive_ball o op'' hx
  have d₁ : Disjoint (range e₁) (⋃ i, range (s i)) := disjoint_left.mpr fun _ h => (sub h).1.1
  obtain ⟨Φ,mov⟩ := lemma_7_2 J s es o e₀ e₁ h₀ pos d₀ d₁
  exact ⟨e₁,Φ,pos,mov,d₁,disjoint_left.mpr fun _ h => (sub h).1.2,
    disjoint_left.mpr fun _ h => (sub h).2⟩

end SurfaceConcordance.Sum.Glue
