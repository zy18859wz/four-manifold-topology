import SurfaceConcordance.InsertFormula
/-! Moving the basepoint to the attaching site and back. In particular the
lift on the sphere is required to pass through the lift on the cylinder. -/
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

theorem represents_cast {x y : X} (a : C(T,X)) (h : a c.pole = y)
    (γ : Path x y) (δ : Path x (a c.pole)) (same : ∀ t, δ t = γ t)
    (e : PiThree X x ≃ PiThree X y)
    (spec : ∀ (α : PiThree X x) (b : GenLoop (Fin 3) X y),
      e α = Additive.ofMul ⟦b⟧ ↔
        ∃ w : GenLoop (Fin 3) X x, Additive.ofMul ⟦w⟧ = α ∧ movingBoundary γ w b)
    (α : PiThree X x) (eq : e α = atPole c a h) : Represents c a δ α := by
  subst y
  have t : δ = γ := Path.ext (funext same)
  subst δ
  exact (spec α (cubeLoop c a)).mp eq

theorem pole_congr {x : X} (a d : C(T,X)) (ha : a c.pole = x) (hd : d c.pole = x)
    (eq : a = d) : atPole c a ha = atPole c d hd := by subst d; rfl

variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]
variable [PathConnectedSpace E] [ConnectedSpace X] [CompactSpace T] [SimplyConnectedSpace T]
    (o : OrientedAtlas 4 X) (v : E)

include hf hp hb in
theorem sphere_lift :
    ∃ L : C(T,E), L c.pole = F P.x.1 ∧ ∀ z, p (L z) = (b z).1 := by
  let _ := chart_locallyPathConnected (M:=T) (𝓡 3)
  have over : p (F P.x.1) = (ContinuousMap.fst.comp b) c.pole :=
    (congrFun hf _).trans (congrArg Prod.fst hb).symm
  have h : ∃! L : C(T,E), L c.pole = F P.x.1 ∧ (p : E → X) ∘ L = ContinuousMap.fst.comp b := by
    apply hp.existsUnique_continuousMap_lifts_of_range_le over
    rintro _ ⟨r,rfl⟩
    rw [Subsingleton.elim r 1,map_one]
    exact Subgroup.one_mem _
  obtain ⟨l,⟨e,q⟩,_⟩ := h
  exact ⟨l,e,congrFun q⟩

def moveClass {x y : X} (ν : Path x y) : PiThree X x ≃ PiThree X y :=
  (External.transport_three ν).choose

def access (P : Pinch S c) (f : C(S,X)) (p : C(E,X)) (F : C(S,E))
    (hf : (p : E → X) ∘ F = f) (v : E) (γ : Path v (F P.x.1)) : Path (p v) (f P.x.1) :=
  (γ.map p.continuous).cast rfl (congrFun hf P.x.1).symm

theorem pinch_family (γ : Path v (F P.x.1)) (sc : SmoothChart c) (fi : Function.Injective f)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) :
    ∀ α : PiThree X (p v),
      ∃ b : C(T,X × I), ∃ hb : b c.pole = (f P.x.1,P.x.2),
      ∃ int : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1,
        atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) = moveClass (access P f p F hf v γ) α ∧
        (P.inserted f b hb int).terminalLift p hp F hf = F ∧
        continuousQLift (P.inserted f b hb int) p v hp F hf fi fi sf sf = mH o p v α := by
  let ν := access P f p F hf v γ
  let e := moveClass ν
  have spec := (External.transport_three ν).choose_spec
  intro α
  obtain ⟨b,hb,cls,ord,single,compact,fin⟩ :=
    External.immersed_representative c sc (f P.x.1,P.x.2) P.ht (e α)
  obtain ⟨L,pole,proj⟩ := sphere_lift P f b hb p hp F hf
  let δ : Path v (L c.pole) := γ.cast rfl pole
  have eq : p.comp L = ContinuousMap.fst.comp b := ContinuousMap.ext proj
  have pt : p.comp L c.pole = f P.x.1 := (proj _).trans (congrArg Prod.fst hb)
  have rep : Represents c (p.comp L) (δ.map p.continuous) α :=
    represents_cast _ pt ν _ (fun _ => rfl) e spec α
      (cls.symm.trans (pole_congr _ _ pt _ eq).symm)
  exact ⟨b,hb,ord.2.1,cls,P.terminal f b hb ord.2.1 p hp F hf L proj pole,
    inserted_q P f b hb ord.2.1 p hp F hf L proj pole o v δ α fi sf ord single rep⟩

end SurfaceConcordance.Sphere
