import SurfaceConcordance.InsertComparison
/-! Section 6.1 as stated for generic representatives. The calculation is
valid even if the differential is singular on the diagonal. -/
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
    [SecondCountableTopology T] [SecondCountableTopology X] [SimplyConnectedSpace T]
    [ConnectedSpace X] (o : OrientedAtlas 4 X) (p : C(E,X)) (v : E)
    (hp : IsCoveringMap (p : E → X)) (c : Chart T) (sc : SmoothChart c)
    (a : C(T,X × I)) (L : C(T,E)) (proj : ∀ z, p (L z) = (a z).1)
    (γ : Path v (L c.pole)) (α : PiThree X (p v))

include sc in
theorem mH_eq_generic (h : Regular a)
    (cls : moveClass ((γ.map p.continuous).cast rfl (proj c.pole).symm) α =
      atPole c (ContinuousMap.fst.comp a) rfl) :
    mH o p v α = parity a p v L h hp proj := by
  let ν : Path (p v) (a c.pole).1 := (γ.map p.continuous).cast rfl (proj c.pole).symm
  obtain ⟨b,hb,eq,ord,_,_,_⟩ := External.immersed_representative c sc (a c.pole) (h.2.1 _)
    (atPole c (ContinuousMap.fst.comp a) rfl)
  have rb : Regular b := ⟨ord.1,ord.2.1,ord.2.2.2.1⟩
  obtain ⟨R,lift,pole,same⟩ := compare_based p v hp c.pole a b h rb L proj hb
    (based_homotopy c _ _ rfl (congrArg Prod.fst hb) eq.symm)
  let δ : Path v (R c.pole) := γ.cast rfl pole
  have pt : p.comp R c.pole = (a c.pole).1 := (lift _).trans (congrArg Prod.fst hb)
  have rep : Represents c (p.comp R) (δ.map p.continuous) α :=
    represents_cast _ pt ν _ (fun _ => rfl) (moveClass ν)
      (External.transport_three ν).choose_spec α
      (cls.trans (eq.symm.trans
        (pole_congr _ (ContinuousMap.fst.comp b) pt _ (ContinuousMap.ext lift)).symm))
  exact (mH_eq o p v hp c b R lift δ α rep ord).trans same.symm

end SurfaceConcordance.Sphere
