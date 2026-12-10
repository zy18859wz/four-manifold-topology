import EmbeddedSurfaces.Geometry.AnnularCutCover

/-! A loop given by an outside path, one crossing between the two banks
inside the annulus, and an outside return gives one HNN letter up to the
two cut-vertex factors. No angular restriction is imposed on the middle path. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 550000
namespace EmbeddedSurfaces.Geometry.AnnularCutCrossing
variable {X : Type} [TopologicalSpace X] (P : StarCover Unit Bool X)

private theorem crossingClasses (base : P.preferred=false) (sur : Surjective (P.right () false))
    (x : P.E () false) (y : P.E () true)
    (a : Arrow P.center (P.leftInclusion () false x))
    (m : Arrow (P.rightInclusion () false x) (P.rightInclusion () true y))
    (b : Arrow (P.leftInclusion () true y) P.center) :
    ∃ u v : P.CenterGroup,
      toLoop (a.map (into P.U) ▷ m.map (into (P.V ())) ▷ b.map (into P.U))=
        P.fromU u * (P.stableLetter () true)⁻¹ * P.fromU v := by
  let e := Transport.normalizedPathClass (P.overlapBasepoint () false) x
  let f := Transport.normalizedPathClass (P.overlapBasepoint () true) y
  let i := P.leftPath () false ▷ e.map (P.leftInclusion () false)
  let j := P.leftPath () true ▷ f.map (P.leftInclusion () true)
  let s := P.rightPath () false ▷ e.map (P.rightInclusion () false)
  let t := P.rightPath () true ▷ f.map (P.rightInclusion () true)
  let top := toLoop (a ▷ i.symm)
  let mid := toLoop (s ▷ m ▷ t.symm)
  let bot := toLoop (j ▷ b)
  obtain ⟨w,hw⟩ := sur mid
  have earlier : P.fromU (P.left () false w) = P.fromV () mid := by
    rw [P.compat,hw,←base,P.stableLetter_preferred,map_one]
    rfl
  refine ⟨top * P.left () false w,bot,?_⟩
  rw [map_mul,earlier]
  apply toPathClass_injective
  simp only [top,mid,bot,StarCover.fromU,StarCover.fromV,StarCover.stableLetter,
    toPathClass_toLoop,toPathClass_mul,toPathClass_inv,toPathClass_mapBasedLoops,
    show P.connectingPath () P.preferred=P.connectingPath () false from congrArg (P.connectingPath ()) base]
  simp [i,j,s,t,StarCover.connectingPath,P.bridge_map,Path.Homotopic.Quotient.trans_assoc]

private theorem recover {x y : X} (p : Path x y) (U : Set X) (hp : ∀ t,p t∈U) :
    (restrictPath p U hp).map (into U).continuous=p := Path.ext (funext fun _ => rfl)

/-- Literal paths suffice. The first and third lie in the cut complement,
and the middle path lies in the annulus from the preferred to the other bank. -/
theorem crossing (base : P.preferred=false) (sur : Surjective (P.right () false))
    (x : P.E () false) (y : P.E () true) (a : Path P.basepoint x.val)
    (m : Path x.val y.val) (b : Path y.val P.basepoint)
    (ha : ∀ t,a t∈P.U) (hm : ∀ t,m t∈P.V ()) (hb : ∀ t,b t∈P.U) :
    ∃ u v : P.CenterGroup, toLoop (.mk ((a.trans m).trans b))=
      P.fromU u * (P.stableLetter () true)⁻¹ * P.fromU v := by
  let A : Arrow P.center (P.leftInclusion () false x) := .mk (restrictPath a P.U ha)
  let M : Arrow (P.rightInclusion () false x) (P.rightInclusion () true y) := .mk (restrictPath m (P.V ()) hm)
  let B : Arrow (P.leftInclusion () true y) P.center := .mk (restrictPath b P.U hb)
  obtain ⟨u,v,h⟩ := crossingClasses P base sur x y A M B
  refine ⟨u,v,?_⟩
  simpa only [A,M,B,←Path.Homotopic.Quotient.mk_map,Path.Homotopic.Quotient.mk_trans,
    recover,Path.Homotopic.Quotient.trans_assoc] using h

variable [T2Space X] (j : C(Rim.Annulus,X)) (emb : IsOpenEmbedding j) (d : ℝ) (hd : 0≤d)
  (conn : IsPathConnected (AnnularCut.removed j d)ᶜ)
  (essential : Injective (RimIncidence.onLoops (AnnularCut.core j) 1))
local notation "D" => AnnularCut.cover j emb d hd conn
local notation "pres" => AnnularCut.presentation j emb d hd conn essential

/-- In actual cut coordinates, the oriented once-crossing word is in the
cut-group double coset of the inverse letter, and the reverse traversal is
in the double coset of the forward letter with the opposite cut factors. -/
theorem presented (x : (D).E () false) (y : (D).E () true)
    (a : Path (D).basepoint x.val) (m : Path x.val y.val) (b : Path y.val (D).basepoint)
    (ha : ∀ t,a t∈(AnnularCut.removed j d)ᶜ) (hm : ∀ t,m t∈range j)
    (hb : ∀ t,b t∈(AnnularCut.removed j d)ᶜ) :
    let γ := toLoop (.mk ((a.trans m).trans b))
    ∃ u v : (D).CenterGroup, pres γ=HNNExtension.of u * HNNExtension.t⁻¹ * HNNExtension.of v ∧
      pres γ⁻¹=HNNExtension.of v⁻¹ * HNNExtension.t * HNNExtension.of u⁻¹ := by
  obtain ⟨u,v,h⟩ := crossing (D) rfl (AnnularCut.bank_isomorphisms j emb d hd conn false).2 x y a m b ha hm hb
  refine ⟨u,v,?_,?_⟩
  · rw [h,map_mul,map_mul,map_inv,AnnularCut.cut_inclusion,AnnularCut.cut_inclusion,AnnularCut.stable_letter]
  · rw [map_inv,h,map_mul,map_mul,map_inv,AnnularCut.cut_inclusion,AnnularCut.cut_inclusion,AnnularCut.stable_letter]
    simp [mul_assoc]
end EmbeddedSurfaces.Geometry.AnnularCutCrossing
#print axioms EmbeddedSurfaces.Geometry.AnnularCutCrossing.crossing
#print axioms EmbeddedSurfaces.Geometry.AnnularCutCrossing.presented
