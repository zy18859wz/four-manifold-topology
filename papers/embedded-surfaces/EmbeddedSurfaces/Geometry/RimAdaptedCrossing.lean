import EmbeddedSurfaces.Geometry.AnnularCutCrossing
import EmbeddedSurfaces.Geometry.RimHistoryHNN
import EmbeddedSurfaces.Algebra.HNNBankChange

/-! Mark the outgoing HNN traversal by the actual next once-crossing
curve. Conjugating the negative peripheral changes its bank access. The
old vertex inclusion, previous core and the full longitude insertion survive. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open RimIncidence HNNLongitude

/-- Simultaneous adaptation of the cut marking and of the two push-off
homomorphisms in the same exterior group. The conjugator lies in the
cut group; inverting the traversal gives the forward adapted letter. -/
def Adapted {R P G : Type*} [Group R] [Group P] [Group G] (c : Cut R)
    (i : P ≃* c.extension) (f g : P →* G) (z : G) (γ : P) : Prop :=
  ∃ a : R, let k := BankChange.cut c a
           let j := BankChange.presentation c a i
           cutInclusion k j=cutInclusion c i ∧ curve k j=curve c i ∧
           (∃ b : R,γ=MulAut.conj (cutInclusion c i b) (HNNLongitude.crossing k j)⁻¹) ∧
           Inserted k j f g z

private theorem adapt {R P G : Type*} [Group R] [Group P] [Group G] (c : Cut R)
    (i : P ≃* c.extension) (f g : P →* G) (z : G) (γ : P)
    (h : Inserted c i f g z) (u v : R) (word : i γ=HNNExtension.of u*HNNExtension.t⁻¹*HNNExtension.of v) :
    Adapted c i f g z γ := by
  let a:=u⁻¹*v⁻¹
  refine ⟨a,BankChange.inclusion c a i,BankChange.same_curve c a i,⟨u,BankChange.follows c i u v γ word⟩,?_⟩
  obtain ⟨hc,eqn⟩:=h
  let b:=BankChange.marking c a
  obtain ⟨hc',same⟩:=BankChange.insertion c a (f.comp i.symm.toMonoidHom) z hc
  refine ⟨hc',?_⟩
  exact (congrArg (fun j : c.extension →* G => j.comp b.toMonoidHom) eqn).trans same

section Collar
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (j : C(Annulus,Y)) (emb : IsOpenEmbedding j)
    (d : ℝ) (hd : 0≤d) (con : IsPathConnected (AnnularCut.removed j d)ᶜ)
    (inj : Injective (onLoops (AnnularCut.core j) 1))
local notation "P₀" => AnnularCut.cover j emb d hd con
local notation "Q₀" => Loops Y (P₀).basepoint
variable {G : Type*} [Group G] (f g : Loops Y (AnnularCut.cover j emb d hd con).basepoint →* G) (z : G)

/-- The adapted equations for this actual annulus. -/
def AdaptedAnnulus (γ : Q₀) : Prop :=
  @Adapted (P₀).CenterGroup Q₀ G _ _ _ (AnnularCut.cut j emb d hd con inj)
    (AnnularCut.presentation j emb d hd con inj) f g z γ

theorem adaptPaths (inserted : AnnularInsertion j emb d hd con inj f g z)
    (x : (P₀).E () false) (y : (P₀).E () true)
    (a : Path (P₀).basepoint x.val) (m : Path x.val y.val) (b : Path y.val (P₀).basepoint)
    (ha : ∀ t,a t∈(AnnularCut.removed j d)ᶜ) (hm : ∀ t,m t∈range j) (hb : ∀ t,b t∈(AnnularCut.removed j d)ᶜ) :
    AdaptedAnnulus j emb d hd con inj f g z (toLoop (.mk ((a.trans m).trans b))) := by
  obtain ⟨u,v,h,_⟩ := AnnularCutCrossing.presented j emb d hd con inj x y a m b ha hm hb
  exact adapt _ _ f g z _ inserted u v h
end Collar
end EmbeddedSurfaces.Geometry.Rim.NormalUpdate

namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence Cutoff NormalUpdate RoofStep Amalgam
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)

/-- For any prefix, the next site's HNN marking can be adapted to the
specified physical curve through the band, while retaining the simultaneous
formula on every loop of the actual new section. -/
theorem Embedded.adapted_hnn (l : List (Site S)) (A : Site S)
    (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    let B₀ := B.perform l
    let c := B₀.block A
    let s := A.cutoff
    let h := B₀.aligned A
    let emb := AnnularCutTraversal.embedding c
    let wide := AnnularCut.thick_connected A.cylinder emb s.d s.hd.le conn
    let P := AnnularCutTraversal.diagram c s wide
    let q := P.basepoint
    let L := oldEdge c s
    let K := RimSurgery.knotEdge (meridian s.normalCircle 1)
    ∃ (lead : Path q (entry c s 1)) (hq : q∈access c s),
      ∀ (x : P.E () false) (y : P.E () true)
        (a : Path q x.val) (m : Path x.val y.val) (b : Path y.val q),
        (∀ t,a t∈(AnnularCut.removed A.cylinder s.d)ᶜ) → (∀ t,m t∈range A.cylinder) →
        (∀ t,b t∈(AnnularCut.removed A.cylinder s.d)ᶜ) →
        AdaptedAnnulus A.cylinder emb s.d s.hd.le wide essential
          ((left L K).comp ((oldMark c s B₀.tube h 1 lead).symm.toMonoidHom.comp (B₀.push q)))
          ((normalMark c s B₀.tube A.framed h 1 lead hq).toMonoidHom.comp ((B₀.next A).push q))
          (right L K (Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1),1))⁻¹
          (toLoop (.mk ((a.trans m).trans b))) := by
  obtain ⟨_,lead,hq,step⟩:=B.history_hnn l A conn essential
  refine ⟨lead,hq,fun x y a m b ha hm hb => ?_⟩
  exact adaptPaths _ _ _ _ _ _ _ _ _ step x y a m b ha hm hb

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.adaptPaths
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.adapted_hnn
