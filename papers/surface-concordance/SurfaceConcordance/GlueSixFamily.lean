import SurfaceConcordance.GlueSixDouble
import SurfaceConcordance.MoveMark
import SurfaceConcordance.FamilyCover

/-! The same lifts for all indices, chosen by the initial base path in the
character cover. The center separation is deduced from the actual based cores. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Band Band.Family Manifold
variable {S M X W : Type*} [TopologicalSpace S] [TopologicalSpace M]
  [TopologicalSpace X] [TopologicalSpace W] {f : C(S,X)}
    (B : ℕ+ → Band.Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (i : C(X,W)) (s : S) {x : W} (a : Path x (i (f s)))
    (χ : FundamentalGroup W x →* Bit) (D : SubgroupCover x χ.ker)
    (kill : surfaceImage (i.comp f) s a ≤ χ.ker)
    (cores : ∀ n, ∃ (e : C(M × ℝ,X)) (b : Band.Cylinder → M) (O : Set X)
       (t : FundamentalGroup W x), Adapted (B n) e b O ∧ Band.IsCore e b i f s a t ∧ χ t = oddBit)
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [SecondCountableTopology S] [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]

include kill cores in
theorem preferred_family [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    [ChartedSpace (Euc 4) D.Total] [IsManifold (𝓡 4) ∞ D.Total]
    [SecondCountableTopology D.Total] [T2Space D.Total]
    (ei : IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ i)
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ D.projection) :
    ∃ U : Finset ℕ+ → C(S,D.Total),
      (∀ L, (D.projection : D.Total → W) ∘ U L = i.comp (member B L disj sm ef)) ∧
      U ∅ s = (preferredPoint D.projection D.covering D.point (i.comp f) s
        (a.cast D.over rfl)).val ∧
      ∀ L R, ∃ A : C(S × I,D.Total), (∀ z,D.projection (A z) = i (draw B L R z)) ∧
        (∀ z, A (z,0) = U L z) ∧ (∀ z, A (z,1) = U R z) ∧
        ContMDiff (cyl 2) (𝓡 4) ∞ A ∧
        ∀ r, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => A (z,r)) := by
  rcases D with @⟨E,top,pc,p,hp,v,hv,im⟩
  subst x
  have he : FundamentalGroup.mapOfEq p (rfl : p v = p v) = FundamentalGroup.map p v := by
    ext w
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [he] at im
  have mem (g : FundamentalGroup S s) : basedImageLoop p v (i.comp f) s a g ∈ pointedSubgroup p v :=
    le_of_eq im.symm (kill ⟨g,rfl⟩)
  obtain ⟨F,start,hf⟩ := (existsUnique_preferredLift p hp v (i.comp f) s a mem).exists
  have away (n) : (B n).tubeLift i p hp F hf (Band.center 0) ≠ (B n).tubeLift i p hp F hf (Band.center half) := by
    obtain ⟨e,b,O,t,ad,core,odd⟩ := cores n
    have lab := ad.core_label i ei.isEmbedding.injective p hp v s a F hf start
      ef.isEmbedding.injective t core
    intro eq
    have ht := (label_identity_iff _ t).mp (lab.symm.trans
      ((fiberPairLabel_identity_iff p v hp _).mpr eq.symm))
    exact odd_ne (odd.symm.trans (show χ t = 1 from le_of_eq im ht))
  refine ⟨fun L => sheet B disj L sm ef i p hp F hf,
    fun L => projects B disj L sm ef i p hp F hf,?_,
    fun L R => lifted_isotopy B disj L R sm ef i p hp F hf ei dp away⟩
  exact (DFunLike.congr_fun (sheet_empty B disj sm ef i p hp F hf) s).trans start

end SurfaceConcordance.Sum.Glue.Six
