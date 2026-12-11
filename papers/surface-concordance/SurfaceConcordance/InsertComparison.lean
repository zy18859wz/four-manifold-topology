import SurfaceConcordance.InsertFamily

/-! The continuous based homotopy is regularized before lifting. The
selected point in the fiber cannot move over the prescribed constant path. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Topology Geometric FamilyLocus FamilyParity SpatialCount CircleCount
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ T]
variable [T2Space T] [T2Space X] [CompactSpace T] [PathConnectedSpace E]
    [SecondCountableTopology T] [SecondCountableTopology X]
    (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (x : T) (a b : C(T,X × I)) (ra : Regular a) (rb : Regular b)
    (L : C(T,E)) (proj : ∀ z, p (L z) = (a z).1)

theorem parity_congr (R : C(T,E)) (lift : ∀ z, p (R z) = (a z).1) (e : L = R) :
    parity a p v L ra hp proj = parity a p v R ra hp lift := by subst R; rfl

theorem compare_based (same : b x = a x)
    (hom : (ContinuousMap.fst.comp a).HomotopicRel (ContinuousMap.fst.comp b) {x}) :
    ∃ R : C(T,E), ∃ lift : ∀ z, p (R z) = (b z).1,
      R x = L x ∧ parity a p v L ra hp proj = parity b p v R rb hp lift := by
  obtain ⟨H,rfl,rfl,fixed,hi,sm,tr⟩ := External.based_pair_family (n:=3) (m:=4)
    x a b ra.1 rb.1 ra.2.1 rb.2.1 ra.2.2 rb.2.2 same hom
  let K := ContinuousMap.fst.comp H
  have h0 : ∀ z, K (0,z) = p (L z) := fun z => (proj z).symm
  let G := hp.liftHomotopy K L h0
  have lift (z) : p (G z) = (H z).1 := congrFun (hp.liftHomotopy_lifts K L h0) z
  have hG : slice G 0 = L := ContinuousMap.ext fun z => hp.liftHomotopy_zero K L h0 z
  have stay (r : I) : p (G (r,x)) = (H (0,x)).1 := (lift _).trans (congrArg Prod.fst (fixed r))
  have base : G (1,x) = L x := (hp.const_of_comp
    (G.continuous.comp (continuous_id.prodMk continuous_const))
    (fun r t => (stay r).trans (stay t).symm) 1 0).trans (hp.liftHomotopy_zero K L h0 x)
  refine ⟨slice G 1,fun z => lift (1,z),base,?_⟩
  have eq := parity_family p v hp H G lift ra rb hi sm tr
  exact (parity_congr p v hp _ ra L proj _ (fun z => lift (0,z)) hG.symm).trans eq

end SurfaceConcordance.Sphere
