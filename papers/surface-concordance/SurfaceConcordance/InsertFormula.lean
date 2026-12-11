import SurfaceConcordance.InsertSafe
import SurfaceConcordance.InsertPerturb
/-! The obstruction of an actual pinched cylinder. -/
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
variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]
variable [PathConnectedSpace E] [ConnectedSpace X] [CompactSpace T] [SimplyConnectedSpace T]
    (o : OrientedAtlas 4 X) (v : E) (γ : Path v (L c.pole)) (α : PiThree X (p v))

include pole proj in
theorem inserted_q (fi : Function.Injective f) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (ord : Ordinary b) (single : ∀ z, b z = (f P.x.1,P.x.2) → z = c.pole)
    [CompactSpace (OrderedDouble b)] [Finite (Raw b)]
    (rep : Represents c (p.comp L) (γ.map p.continuous) α) :
    continuousQLift (P.inserted f b hb int) p v hp F hf fi fi sf sf = mH o p v α := by
  let A := P.inserted f b hb int
  obtain ⟨K,cl,sub,contains⟩ := P.fixed_core f b single hb
  have eqL : A.liftFrom p hp F hf = _ := P.lift_eq f b hb int p hp F hf L proj pole
  have hsafe : Different (spacetime p (liftedMap A p hp F hf)) (spaceLift (liftedMap A p hp F hf)) ⊆
      pieces P.j.source K := by
    rw [spacetime_liftedMap]
    change Different A.map (A.liftFrom p hp F hf) ⊆ _
    rw [eqL]
    exact safe P f b hb int F L pole fi single K contains
  have ctrl := control_pairs p hp (liftedMap A p hp F hf) _ (pieces_open P.j.open_source K) hsafe
  obtain ⟨B,rel,reg,agree,only,matchL⟩ := perturb P f b hb int p hp F hf fi sf ord cl sub ctrl
  rw [spacetime_liftedMap] at only
  let R := B.liftFrom p hp F hf
  have patch : Patch b B.map P.j K := ⟨cl,sub,⟨P.sph,fun _ h => P.same _ h⟩,agree,contains⟩
  have req (u) (h : u ∈ K) : R u = L (P.j u) := by
    have e₀ : A.map u = b (P.j u) := P.from_source (cylinder f) b hb (sub h)
    have eq : R u = A.liftFrom p hp F hf u := matchL u
      ((B.liftFrom_projects p hp F hf u).trans
        ((congrArg Prod.fst ((agree u h).trans e₀.symm)).trans (A.liftFrom_projects p hp F hf u).symm))
    rw [eq,eqL,P.from_source _ _ _ (sub h)]
  let _ := covered_hausdorff hp
  let _ := different_lc B R fi fi reg
  let _ := finite_sphere_count _ (mapLabel p v b L proj)
  let _ := finite_crossed p v B.map R (B.liftFrom_projects p hp F hf) hp
  rw [continuousQLift_eq_of_representative _ _ _ _ _ _ _ _ _ _ B rel reg,
    mH_eq o p v hp c b L proj γ α rep ord]
  exact patch_count p hp v b B.map L R proj (B.liftFrom_projects p hp F hf) patch req only

end SurfaceConcordance.Sphere
