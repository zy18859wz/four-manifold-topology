import SurfaceConcordance.FamilyEnumeration
import SurfaceConcordance.MoveSum

/-! Compute the ambient geometric vector at the literal coincidences of the
superposed map. The lemma on its lifted values is supplied separately. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)
variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
variable {W E : Type*} [TopologicalSpace W] [T2Space W] [TopologicalSpace E] [PathConnectedSpace E]
    (i : C(X,W)) (hi : Function.Injective i)
    (p : C(E,W)) (v : E) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)
    (α : ∀ n, Path v (F ((B n).site 0)))
    (nt : ∀ n, (B n).basedCore i p hp F hf (α n) ∉ pointedSubgroup p v)

theorem sum_from_lifts (U : C(S,E)) (hu : (p : E → W) ∘ U = i.comp (member B L disj sm ef))
    (h : ∀ n ∈ L ∆ R, ∀ x,
      ((track B L R disj sm ef).intoAmbient i).liftFrom p hp U hu ((B n).point x) =
        (B n).tubeLift i p hp F hf (center x)) :
    qLiftInAmbient i hi (track B L R disj sm ef) p v hp U hu
      (member_injective B disj L sm ef) (member_injective B disj R sm ef)
      (generic B disj L R sm ef) =
      ∑ n ∈ L ∆ R, Finsupp.single ((B n).coordinate i p hp F hf (α n) (nt n)) 1 := by
  let A := track B L R disj sm ef
  let T := A.intoAmbient i
  let lift := T.liftFrom p hp U hu
  let d := SpatialCount.mapLabel p v T.map lift (T.liftFrom_projects p hp U hu)
  let D := fun n => (B n).coordinate i p hp F hf (α n) (nt n)
  letI := covered_hausdorff hp
  letI := ambient_different_lc i hi A lift (member_injective B disj L sm ef)
    (member_injective B disj R sm ef) (generic B disj L R sm ef)
  letI := SpatialCount.finite_crossed p v T.map lift (T.liftFrom_projects p hp U hu) hp
  let a := orderedIntoAmbient i hi A
  let e := fun n => a ∘ circle B disj L R sm ef n
  have sur (z : OrderedDouble T.map) : ∃ n x, e n x = z := by
    obtain ⟨q,rfl⟩ := a.surjective z
    obtain ⟨n,x,rfl⟩ := cover B disj L R sm ef q
    exact ⟨n,x,rfl⟩
  apply Toggle.vector_eq (L ∆ R) D d e
    (fun n => a.continuous.comp (ce B disj L R sm ef n))
    (fun n => a.injective.comp (inj B disj L R sm ef n))
    (fun n x => congrArg a (sw B disj L R sm ef n x))
    (fun n m x y he => sep B disj L R sm ef n m x y (a.injective he)) sur
  intro n x
  change fiberPairLabel p v (lift ((B n.val).point x))
    (lift ((B n.val).point (x+half))) _ = _
  have he (y) : lift ((B n.val).point y) =
      (B n.val).tubeLift i p hp F hf (center y) := h _ n.property y
  generalize_proofs eq
  revert eq
  rw [he,he]
  intro eq
  exact (B n.val).label_core_all i p hp F hf (α n.val) x

end SurfaceConcordance.Band.Family
