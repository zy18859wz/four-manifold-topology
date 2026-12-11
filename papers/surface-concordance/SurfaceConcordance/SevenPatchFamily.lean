import SurfaceConcordance.SevenPatch

/-! Members and whole tracks across a surface replacement. In the
special case of a protected compact set containing the original
surface, the new surface is the actual composite, and every track is
the pointwise transported track. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(S,X)} {g : C(S,Y)} [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y]
    (j : X → Y) (U : Set X) (inj : InjOn j U)
    (loc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (agree : EqOn g (j ∘ f) (f ⁻¹' U)) (noNew : g ⁻¹' (j '' U) ⊆ f ⁻¹' U)
    (B : ℕ+ → Patch f) (inside : ∀ n, range (B n).P ⊆ U)
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P))
    [ChartedSpace (Euc 2) S] [T2Space S]
    (sm : ∀ n, (B n).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)

local notation "T" => transfer B j U inj loc agree noNew inside
local notation "D" => transfer_disjoint j U inj loc agree noNew B inside disj
local notation "M" => transfer_smooth j U inj loc agree noNew B inside sm

theorem transfer_member (L : Finset ℕ+) :
    EqOn (member T L D M eg) (j ∘ member B L disj sm ef) (f ⁻¹' U) :=
  fun x h => transfer_draw j U inj loc agree noNew B inside L L x h 0

theorem transfer_track (L R : Finset ℕ+) :
    EqOn (track T L R D M eg).map (Prod.map j id ∘ (track B L R disj sm ef).map)
      ((f ⁻¹' U) ×ˢ (univ : Set I)) :=
  fun z h => Prod.ext (transfer_draw j U inj loc agree noNew B inside L R z.1 h.1 z.2) rfl

theorem transfer_complement (L R : Finset ℕ+) (x : S) (hx : f x ∉ U) (r : I) :
    member T L D M eg x = g x ∧ (track T L R D M eg).map (x,r) = (g x,r) ∧
    member B L disj sm ef x = f x ∧ (track B L R disj sm ef).map (x,r) = (f x,r) := by
  have a := draw_outside j U inj loc agree noNew B inside L L x hx 0
  have b := draw_outside j U inj loc agree noNew B inside L R x hx r
  exact ⟨a.1,Prod.ext b.1 rfl,a.2,Prod.ext b.2 rfl⟩

/-- Every ordered pair of distinct coincident points, even its time
coordinate, is unchanged on the common source. -/
theorem transfer_pairs (L R : Finset ℕ+) (z w : S × I) (ne : z ≠ w) :
    (track T L R D M eg).map z = (track T L R D M eg).map w ↔
    (track B L R disj sm ef).map z = (track B L R disj sm ef).map w := by
  constructor
  · intro h
    obtain ⟨i,x,hz,hw⟩ := pairs T D L R eg.isEmbedding.injective ne h
    exact (pair B L R i.val i.property x z w hz hw disj).2
  · intro h
    obtain ⟨i,x,hz,hw⟩ := pairs B disj L R ef.isEmbedding.injective ne h
    exact (pair T L R i.val i.property x z w hz hw D).2

variable (sub : range f ⊆ U)

def protectedMap (j : X → Y) (U : Set X)
    (loc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (f : C(S,X)) (sub : range f ⊆ U) : C(S,Y) :=
  ⟨j ∘ f,continuous_iff_continuousAt.mpr fun x =>
    (loc _ (sub (mem_range_self x))).contMDiffAt.continuousAt.comp f.continuous.continuousAt⟩

include inj ef in
theorem protected_embedding [CompactSpace S] [T2Space Y]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ Y]
    [SecondCountableTopology S] [SecondCountableTopology Y] :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (protectedMap j U loc f sub) := by
  have sm : ContMDiff (𝓡 2) (𝓡 4) ∞ (j ∘ f) := fun x =>
    (loc _ (sub (mem_range_self x))).contMDiffAt.comp x (ef.contMDiff x)
  refine ⟨?_,(sm.continuous.isClosedEmbedding
    (fun x y e => ef.isEmbedding.injective (inj (sub (mem_range_self x))
      (sub (mem_range_self y)) e))).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro x
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ x
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall sm)
  have d := loc _ (sub (mem_range_self x))
  change Function.Injective (mfderiv (𝓡 2) (𝓡 4) (j ∘ f) x)
  rw [mfderiv_comp x (d.mdifferentiableAt (by simp))
    (ef.contMDiff.mdifferentiable (by simp) x)]
  exact (d.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (ef.isImmersion.mfderiv_injective (by simp) _)

include disj sm ef inj in
theorem protected_family [CompactSpace S] [T2Space Y]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ Y]
    [SecondCountableTopology S] [SecondCountableTopology Y]
    (sub : range f ⊆ U) (inside : ∀ n, range (B n).P ⊆ U) :
    let F := protectedMap j U loc f sub
    ∃ (e : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
      (B' : ℕ+ → Patch F)
      (disj' : Pairwise fun i k => Disjoint (range (B' i).P) (range (B' k).P))
      (sm' : ∀ n, (B' n).Smooth),
    (∀ n, (B' n).j = (B n).j ∧ (B' n).active = (B n).active ∧
      ∀ z, (B' n).P z = j ((B n).P z)) ∧
    (∀ L x, member B' L disj' sm' e x = j (member B L disj sm ef x)) ∧
    ∀ L R z, (track B' L R disj' sm' e).map z =
      Prod.map j id ((track B L R disj sm ef).map z) := by
  let F := protectedMap j U loc f sub
  have eq : EqOn F (j ∘ f) (f ⁻¹' U) := fun _ _ => rfl
  have no : F ⁻¹' (j '' U) ⊆ f ⁻¹' U := fun x _ => sub (mem_range_self x)
  have dr := transfer_draw j U inj loc eq no B inside
  exact ⟨protected_embedding j U inj loc ef sub,transfer B j U inj loc eq no inside,
    transfer_disjoint j U inj loc eq no B inside disj,
    transfer_smooth j U inj loc eq no B inside sm,fun _ => ⟨rfl,rfl,fun _ => rfl⟩,
    fun L x => dr L L x (sub (mem_range_self _)) 0,
    fun L R z => Prod.ext (dr L R z.1 (sub (mem_range_self _)) z.2) rfl⟩

end SurfaceConcordance.Band.Family
