import SurfaceConcordance.JetApproximation

/-! Section 7.4. There is no restriction on the basepoint subgroup.
Simultaneous relative multijet transversality in target dimension six
leaves no off-diagonal pairs and no deficient vertical derivatives. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
open Manifold Jet Filter

theorem normal_finrank {E F H K P Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Y]
    [ChartedSpace H P] [ChartedSpace K Y]
    {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ F K}
    {a b : P → Y} {z : P} (n : NormalSurjective J J' a b z) :
    Module.finrank ℝ F ≤ Module.finrank ℝ E := by
  let L : E →ₗ[ℝ] F := (mfderiv J J' a z).toLinearMap
  let R : E →ₗ[ℝ] F := (mfderiv J J' b z).toLinearMap
  exact LinearMap.finrank_le_finrank_of_surjective (f := L - R) n

abbrev planeModel := (𝓡 4).prod (𝓡 2)
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] {C : Set I}
    {b : S × I → X × Euc 2}
theorem plane_free (full : RegularOff (𝓡 2) planeModel C b) (z : S × I) (hz : z.2 ∉ C) :
    Function.Injective (mfderiv (𝓡 2) planeModel (fun x => b (x,z.2)) z.1) := by
  have codim := full.1 z hz
  simp only [planeModel,Module.finrank_prod,finrank_euclideanSpace_fin] at codim
  let L := (mfderiv (𝓡 2) planeModel (fun x => b (x,z.2)) z.1).toLinearMap
  change Function.Injective L
  rw [← LinearMap.ker_eq_bot]
  by_contra bad
  have d := L.finrank_range_add_finrank_ker
  have k := Submodule.one_le_finrank_iff.mpr bad
  change verticalRank (𝓡 2) planeModel b z + Module.finrank ℝ (LinearMap.ker L) =
    Module.finrank ℝ (Euc 2) at d
  rw [finrank_euclideanSpace_fin] at d
  have small : verticalRank (𝓡 2) planeModel b z ≤ 1 := by omega
  rcases (show verticalRank (𝓡 2) planeModel b z = 0 ∨ verticalRank (𝓡 2) planeModel b z = 1 by omega) with e|e <;> norm_num [e] at codim

theorem plane_fixed {z : S × I}
    (sm : ContMDiff (cyl 2) planeModel ∞ b)
    (emb : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,z.2)).1)) :
    Function.Injective (mfderiv (𝓡 2) planeModel (fun x => b (x,z.2)) z.1) := by
  have m : ContMDiff (𝓡 2) planeModel ∞ (fun x => b (x,z.2)) :=
    sm.comp (contMDiff_id.prodMk contMDiff_const)
  intro u v h
  apply emb.isImmersion.mfderiv_injective (by simp) z.1
  change mfderiv (𝓡 2) (𝓡 4) (Prod.fst ∘ fun x => b (x,z.2)) z.1 u =
    mfderiv (𝓡 2) (𝓡 4) (Prod.fst ∘ fun x => b (x,z.2)) z.1 v
  rw [mfderiv_comp_apply z.1 mdifferentiableAt_fst (m.mdifferentiable (by simp) _),
    mfderiv_comp_apply z.1 mdifferentiableAt_fst (m.mdifferentiable (by simp) _),h]


theorem plane_separates (full : RegularOff (𝓡 2) planeModel C b)
    (t : I) (ht : t ∉ C) : Function.Injective (fun x => b (x,t)) := by
  intro x y e
  by_contra ne
  have h := full.2.1 (x,t) (y,t) ht (fun eq => ne (congrArg Prod.fst eq)) (Prod.ext e rfl)
  have rank := normal_finrank h
  norm_num [Module.finrank_prod,finrank_euclideanSpace_fin,Euc] at rank

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] {f g : C(S,X)}

theorem plane_isotopy (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g) (A : Track f g) :
    ∃ B : C(S × I,X × Euc 2), ContMDiff (cyl 2) planeModel ∞ B ∧
      (∀ᶠ t in 𝓝 (0:I), ∀ x, B (x,t) = (f x,0)) ∧
      (∀ᶠ t in 𝓝 (1:I), ∀ x, B (x,t) = (g x,0)) ∧
      ∀ t, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => B (x,t)) := by
  obtain ⟨a,C,sa,lo,hi,eq,fixed,_⟩ := Jet.perturb_pair ef eg A univ isOpen_univ (fun _ => trivial)
  have cover : ends ⊆ interior C := by
    rintro t (rfl|h)
    · exact mem_interior_iff_mem_nhds.mpr lo
    · exact h ▸ mem_interior_iff_mem_nhds.mpr hi
  obtain ⟨T,ot,et,st⟩ := shrink isOpen_interior cover
  have iT : T ⊆ interior (closure T) := interior_maximal subset_closure ot
  have t₀ := iT (et (Or.inl rfl))
  have t₁ := iT (et (Or.inr rfl))
  let a' : C(S × I,X × Euc 2) := (ContinuousMap.fst.comp a).prodMk (.const _ 0)
  have sm : ContMDiff (cyl 2) planeModel ∞ a' := sa.fst.prodMk contMDiff_const
  obtain ⟨B,sB,fix,_,_,reg⟩ := External.relative_product_multijet
    (𝓡 2) (𝓡 4) (𝓡 2) a' (closure T) univ sm isClosed_closure t₀ t₁ isOpen_univ (fun _ => trivial)
  have pin (t : I) (ht : t ∈ closure T) (x : S) : B (x,t) = ((A.map (x,t)).1,0) := by
    rw [fix _ ht]
    exact Prod.ext (congrArg (fun p : X × ℝ => p.1) (eq (x,t) (interior_subset (st ht)))) rfl
  refine ⟨B,sB,?_,?_,?_⟩
  · filter_upwards [mem_interior_iff_mem_nhds.mp t₀,A.bottom] with t ht hp x
    rw [pin t ht,hp x]
  · filter_upwards [mem_interior_iff_mem_nhds.mp t₁,A.top] with t ht hp x
    rw [pin t ht,hp x]
  intro t
  have slice : ContMDiff (𝓡 2) planeModel ∞ (fun x => B (x,t)) :=
    sB.comp (contMDiff_id.prodMk contMDiff_const)
  have frozen (ht : t ∈ closure T) :
      IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x => (B (x,t)).1) := by
    rw [show (fun x => (B (x,t)).1) = (fun x => (a (x,t)).1) from
      funext fun x => congrArg Prod.fst (fix (x,t) ht)]
    exact fixed t (interior_subset (st ht))
  constructor
  · apply IsImmersionOfComplement.isImmersion (F:=Euc 4)
    intro x
    apply External.interior_rank (𝓡 2) planeModel (Euc 4) (by simp [Euc,Module.finrank_prod])
      _ x BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall slice)
    by_cases ht : t ∈ closure T
    · exact plane_fixed (z:=(x,t)) sB (frozen ht)
    · exact plane_free reg (x,t) ht
  · refine (slice.continuous.isClosedEmbedding ?_).isEmbedding
    by_cases ht : t ∈ closure T
    · exact fun _ _ e => (frozen ht).isEmbedding.injective (congrArg Prod.fst e)
    · exact plane_separates reg t ht

end Geometric
end SurfaceConcordance
