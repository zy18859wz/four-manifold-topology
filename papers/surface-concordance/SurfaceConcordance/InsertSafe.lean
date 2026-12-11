import SurfaceConcordance.InsertGlue
/-! The collapsed separating sphere carries no nonidentity pair. The two
regions may meet in the target. Only genuine mixed pairs survive there. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric SpatialCount CircleCount
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c) (f : C(S,X)) (b : C(T,X × I))
    (hb : b c.pole = (f P.x.1,P.x.2)) (int : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (L : C(T,E)) (proj : ∀ z, p (L z) = (b z).1) (pole : L c.pole = F P.x.1)

theorem safe (fi : Function.Injective f)
    (single : ∀ z, b z = (f P.x.1,P.x.2) → z = c.pole)
    (K : Set (S × I))
    (contains : ∀ z : OrderedDouble b, z.val.1 ∈ P.j.target ∧ P.j.symm z.val.1 ∈ interior K) :
    Different (P.inserted f b hb int).map (P.glue (F.comp ContinuousMap.fst) L pole) ⊆
      pieces P.j.source K := by
  let a := cylinder f
  let R := P.glue a b hb
  have sep {z w : S × I} (hz : z ∈ P.j.source) (hw : w ∉ P.j.source)
      (e : R z = R w) : w ∉ closure P.j.source := by
    intro mem
    change P.glue a b hb z = P.glue a b hb w at e
    rw [P.from_source _ _ _ hz,P.from_outer _ _ _ hw,(P.collapse w).mpr mem] at e
    have tj := P.j.map_source hz
    rw [P.target] at tj
    exact tj (single _ e)
  rintro ⟨z,w⟩ ⟨eq,ne⟩
  change P.glue a b hb z = P.glue a b hb w at eq
  change P.glue (F.comp ContinuousMap.fst) L pole z ≠ P.glue (F.comp ContinuousMap.fst) L pole w at ne
  by_cases hz : z ∈ P.j.source
  · by_cases hw : w ∈ P.j.source
    · rw [P.from_source _ _ _ hz,P.from_source _ _ _ hw] at eq ne
      let q : OrderedDouble b := ⟨(P.j z,P.j w),fun h => ne (congrArg L h),eq⟩
      exact Or.inl ⟨(P.j.left_inv hz) ▸ (contains q).2,(P.j.left_inv hw) ▸ (contains q.swap).2⟩
    · exact Or.inr (Or.inl ⟨hz,sep hz hw eq⟩)
  · by_cases hw : w ∈ P.j.source
    · exact Or.inr (Or.inr ⟨sep hw hz eq.symm,hw⟩)
    · rw [P.from_outer _ _ _ hz,P.from_outer _ _ _ hw] at eq ne
      exact (ne (congrArg F (fi (congrArg Prod.fst eq)))).elim

end SurfaceConcordance.Sphere
