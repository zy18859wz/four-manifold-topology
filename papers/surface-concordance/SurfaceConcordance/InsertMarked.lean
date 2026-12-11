import SurfaceConcordance.InsertAll
/-! The based formulation at the actual point over the base. The lift is
unique and the value is the genuine component count of every generic map. -/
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

theorem stationary {x : X} (c : Chart T) (a : C(T,X)) (eq : a c.pole = x)
    (ν : Path x (a c.pole)) (h : ∀ t, ν t = x) :
    moveClass ν (atPole c a eq) = atPole c a rfl := by
  subst x
  apply ((External.transport_three ν).choose_spec _ (cubeLoop c a)).mpr
  refine ⟨cubeLoop c a,rfl,ContinuousMap.Homotopy.refl _,fun t z hz => ?_⟩
  exact ((cubeLoop c a).property z hz).trans (h t).symm

variable [T2Space T] [T2Space X] [CompactSpace T] [PathConnectedSpace E]
    [SecondCountableTopology T] [SecondCountableTopology X] [SimplyConnectedSpace T]
    [ConnectedSpace X] (o : OrientedAtlas 4 X) (p : C(E,X)) (v : E)
    (hp : IsCoveringMap (p : E → X)) (c : Chart T) (sc : SmoothChart c) (a : C(T,X × I))
    (hb : a c.pole = (p v,Concat.mid))

include hp hb in
theorem marked_lift :
    ∃! L : C(T,E), L c.pole = v ∧ (p : E → X) ∘ L = ContinuousMap.fst.comp a := by
  let _ := chart_locallyPathConnected (M:=T) (𝓡 3)
  apply hp.existsUnique_continuousMap_lifts_of_range_le (congrArg Prod.fst hb).symm
  rintro _ ⟨r,rfl⟩
  rw [Subsingleton.elim r 1,map_one]
  exact Subgroup.one_mem _

include sc in
theorem mH_based (h : Regular a) :
    ∃ L : C(T,E), ∃ proj : ∀ z, p (L z) = (a z).1, L c.pole = v ∧
      mH o p v (atPole c (ContinuousMap.fst.comp a) (congrArg Prod.fst hb)) =
        parity a p v L h hp proj ∧
      ∀ L' : C(T,E), L' c.pole = v → (∀ z, p (L' z) = (a z).1) → L' = L := by
  obtain ⟨L,⟨pole,proj⟩,unique⟩ := marked_lift p v hp c a hb
  let γ := (Path.refl v).cast rfl pole
  refine ⟨L,congrFun proj,pole,?_,fun L' e pr => unique _ ⟨e,funext pr⟩⟩
  exact mH_eq_generic o p v hp c sc a L (congrFun proj) γ _ h
    (stationary c (ContinuousMap.fst.comp a) (congrArg Prod.fst hb)
      ((γ.map p.continuous).cast rfl (congrFun proj c.pole).symm) (fun _ => rfl))

theorem mH_add (α β : PiThree X (p v)) :
    mH o p v (α + β) = mH o p v α + mH o p v β := map_add _ _ _

include c in
theorem crossed_order (L : C(T,E)) (proj : ∀ z, p (L z) = (a z).1)
    (k : Crossed a (pointedSubgroup p v) (mapLabel p v a L proj)) :
    ∃ g, label (pointedSubgroup p v) g = k.val.2.val ∧ orderOf g = 2 := by
  let γ := PathConnectedSpace.somePath v (L c.pole)
  obtain ⟨z,hz⟩ := k.property.2.1.nonempty
  have e := (label_element c.pole a p v L proj γ z).symm.trans (k.property.2.2 z hz)
  refine ⟨_,e,element_order _ c.pole _ a proj (forgetLabel _ k) z hz ?_⟩
  exact fun eq => k.val.2.property.2 (e.symm.trans (congrArg (label _) eq))

end SurfaceConcordance.Sphere
