import SurfaceConcordance.InsertTubeSum
/-! Connecting the two specified lifts. Taking the reverse of the lifted
axis as access path cancels the basepoint transport introduced by the tube. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric Concat
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c)
namespace Tube

theorem return_along_axis {x y : X} (a : C(T,X)) (h : a c.pole = x)
    (γ : Path x y) (η : Path y (a c.pole)) (rev : ∀ t, γ t = η (unitInterval.symm t)) :
    atPole c a rfl = moveClass η (moveClass γ (atPole c a h)) := by
  subst x
  let e := moveClass η
  let β := e.symm (atPole c a rfl)
  obtain ⟨g,eq,H,hH⟩ := ((External.transport_three η).choose_spec β (cubeLoop c a)).mp
    (e.apply_symm_apply (atPole c a rfl))
  have ret : moveClass γ (atPole c a rfl) = Additive.ofMul ⟦g⟧ := by
    apply ((External.transport_three γ).choose_spec _ g).mpr
    exact ⟨cubeLoop c a,rfl,H.symm,fun t z hz => (hH _ z hz).trans (rev t).symm⟩
  rw [ret,eq]
  exact (e.apply_symm_apply _).symm

variable {E : Type*} [TopologicalSpace E]
variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]
variable [PathConnectedSpace E] [ConnectedSpace X] [CompactSpace T] [SimplyConnectedSpace T]
    (o : OrientedAtlas 4 X) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    {f g : C(S,X)} (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (A : Track f g) (B : Track f f) (J : Annulus P) (b : C(T,X × I))
    (D : C(I × Euc 3,X × I))

theorem q_based_tube_sum (δ : Path (F P.x.1) v) (lift : ∀ t, p (δ t) = (D (t,0)).1) (sc : SmoothChart c)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (start : D (0,0) = (f P.x.1,P.x.2)) (finish : D (1,0) = b c.pole)
    (cyl : ∀ z, B.map (J.ann z) = D (z.1,z.2.val))
    (outside : ∀ z, z ∉ range J.ann → z ∉ P.j.source → B.map z = cylinder f (P.d z))
    (inside : ∀ z, z ∉ range J.ann → z ∈ P.j.source → B.map z = b (P.j z))
    (capA : ∀ t u, cylinder f (P.d (J.ann (low t,u))) = D (0,(1-(t:ℝ)) • u.val))
    (capB : ∀ t u, b (P.sph (J.ann (high t,u))) = D (1,(t:ℝ) • u.val))
    (based : b c.pole = (p v,mid)) :
    (concat B A).terminalLift p hp F hf = A.terminalLift p hp F hf ∧
    continuousQLift (concat B A) p v hp F hf fi gi sf sg =
      continuousQLift A p v hp F hf fi gi sf sg + mH o p v (atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst based)) := by
  apply q_tube_sum P o p v hp F hf A B J b D δ.symm sc fi gi sf sg _ start finish cyl outside inside capA capB
  exact return_along_axis (ContinuousMap.fst.comp b) (congrArg Prod.fst based)
    (access P f p F hf v δ.symm)
    (axis (ContinuousMap.fst.comp D) (congrArg Prod.fst start) (congrArg Prod.fst finish))
    (fun t => lift (unitInterval.symm t))

end Tube
end SurfaceConcordance.Sphere
