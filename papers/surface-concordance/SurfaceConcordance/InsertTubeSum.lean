import SurfaceConcordance.InsertSum
import SurfaceConcordance.InsertTube

/-! The geometric annular connected sum, in a product collar before any
track. This uses the actual axis of the joining tube in the class formula. -/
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
variable {E : Type*} [TopologicalSpace E]
variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]
variable [PathConnectedSpace E] [ConnectedSpace X] [CompactSpace T] [SimplyConnectedSpace T]
    (o : OrientedAtlas 4 X) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    {f g : C(S,X)} (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (A : Track f g) (B : Track f f) (J : Annulus P) (b : C(T,X × I))
    (D : C(I × Euc 3,X × I))

theorem q_tube_sum (γ : Path v (F P.x.1)) (sc : SmoothChart c)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g) (α : PiThree X (p v))
    (start : D (0,0) = (f P.x.1,P.x.2)) (finish : D (1,0) = b c.pole)
    (cyl : ∀ z, B.map (J.ann z) = D (z.1,z.2.val))
    (outside : ∀ z, z ∉ range J.ann → z ∉ P.j.source → B.map z = cylinder f (P.d z))
    (inside : ∀ z, z ∉ range J.ann → z ∈ P.j.source → B.map z = b (P.j z))
    (capA : ∀ t u, cylinder f (P.d (J.ann (low t,u))) = D (0,(1-(t:ℝ)) • u.val))
    (capB : ∀ t u, b (P.sph (J.ann (high t,u))) = D (1,(t:ℝ) • u.val))
    (cls : atPole c (ContinuousMap.fst.comp b) rfl =
      moveClass (axis (ContinuousMap.fst.comp D) (congrArg Prod.fst start) (congrArg Prod.fst finish))
        (moveClass (access P f p F hf v γ) α)) :
    (concat B A).terminalLift p hp F hf = A.terminalLift p hp F hf ∧
    continuousQLift (concat B A) p v hp F hf fi gi sf sg =
      continuousQLift A p v hp F hf fi gi sf sg + mH o p v α := by
  obtain ⟨a,ha,base,rel⟩ := contraction P J (f.comp ContinuousMap.fst) (ContinuousMap.fst.comp b)
    (ContinuousMap.fst.comp B.map) (ContinuousMap.fst.comp D) (congrArg Prod.fst start)
    (congrArg Prod.fst finish) (fun z => congrArg Prod.fst (cyl z))
    (fun z h k => congrArg Prod.fst (outside z h k)) (fun z h k => congrArg Prod.fst (inside z h k))
    (fun t u => congrArg Prod.fst (capA t u)) (fun t u => congrArg Prod.fst (capB t u))
  let a' := a.prodMk (ContinuousMap.const T P.x.2)
  have h' : a' c.pole = (f P.x.1,P.x.2) := Prod.ext ha rfl
  have int : ∀ z, 0 < (a' z).2 ∧ (a' z).2 < 1 := fun _ => P.ht
  have eq : atPole c (ContinuousMap.fst.comp a') (congrArg Prod.fst h') =
      moveClass (access P f p F hf v γ) α :=
    (moveClass (axis (ContinuousMap.fst.comp D) (congrArg Prod.fst start)
      (congrArg Prod.fst finish))).injective (base.trans cls)
  have h : RelEnds B (P.inserted f a' h' int) := by
    apply relative_of_projection
    rw [projected]
    exact rel
  have r := h.concat (RelEnds.refl A)
  obtain ⟨term,q⟩ := q_sum P f a' h' int p hp F hf o v A γ sc fi gi sf sg α eq
  exact ⟨(r.terminalLift_eq p hp F hf).trans term,
    (continuousQLift_relEnds _ _ _ _ _ _ _ _ _ _ _ r).trans q⟩

end Tube
end SurfaceConcordance.Sphere
