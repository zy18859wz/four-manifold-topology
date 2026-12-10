import EmbeddedSurfaces.Geometry.AnnularCutTraversal
import EmbeddedSurfaces.Geometry.AnnularCutWidth
import EmbeddedSurfaces.Geometry.RimAccessiblePage
import EmbeddedSurfaces.Geometry.RimIteratedMarking
import EmbeddedSurfaces.Algebra.HNNMarkedInsertion

/-! Compute the entire outgoing section in the actual annular cut presentation.
The access, signed traversal, surgery pushout and inserted longitude use a
single marking. The chosen letter returns through the annulus. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1550000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open FramedTube RimIncidence Cutoff RoofStep Amalgam Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "J" => annulusSource c
local notation "iJ" => AnnularCutTraversal.embedding c
local notation "z₀" => J (1,s.d+1)
local notation "newS" => (nextTube c s D T h).unitSection (ContinuousMap.const _ 1)
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "L" => oldEdge c s
local notation "K" => RimSurgery.knotEdge (meridian s.normalCircle 1)
variable (conn : IsPathConnected (range (AnnularCut.core (annulusSource c)))ᶜ)
  (essential : Injective (onLoops (AnnularCut.core (annulusSource c)) 1))
local notation "wide" => AnnularCut.thick_connected J iJ s.d s.hd.le conn
local notation "P" => AnnularCutTraversal.diagram c s wide
local notation "q" => (P).basepoint
local notation "pres" => AnnularCut.presentation J iJ s.d s.hd.le wide essential
local notation "C" => AnnularCut.cut J iJ s.d s.hd.le wide essential

/-- Compare two homomorphisms of the original group in common HNN coordinates. -/
def Inserted {V Q G : Type*} [Group V] [Group Q] [Group G] (c₀ : HNNLongitude.Cut V)
    (ι : Q ≃* c₀.extension) (f g : Q →* G) (u : G) : Prop :=
  ∃ comm : Commute u (f (ι.symm (HNNExtension.of c₀.plus))),
    g.comp ι.symm.toMonoidHom=HNNLongitude.insert c₀ (f.comp ι.symm.toMonoidHom) u comm

section Abstract
variable {S : Type} [TopologicalSpace S] [T2Space S] (j : C(Annulus,S)) (emb : IsOpenEmbedding j)
    (d : ℝ) (hd : 0≤d) (con : IsPathConnected (AnnularCut.removed j d)ᶜ)
    (inj : Injective (onLoops (AnnularCut.core j) 1))
local notation "P₀" => AnnularCut.cover j emb d hd con
local notation "Q₀" => Loops S (P₀).basepoint
variable {G : Type*} [Group G] (a b : Loops S (AnnularCut.cover j emb d hd con).basepoint →* G) (u : G)

/-- The two homomorphisms agree in the cut and differ by right insertion on the
chosen crossing, expressed as an equality on all HNN words. -/
def AnnularInsertion : Prop :=
  @Inserted (P₀).CenterGroup Q₀ G _ _ _ (AnnularCut.cut j emb d hd con inj)
    (AnnularCut.presentation j emb d hd con inj) a b u

private theorem assemble (v : ∀ w : (P₀).CenterGroup,b ((P₀).fromU w)=a ((P₀).fromU w))
    (t : b ((P₀).stableLetter () true)=a ((P₀).stableLetter () true)*u) :
    AnnularInsertion j emb d hd con inj a b u := by
  let E := AnnularCut.presentation j emb d hd con inj
  unfold AnnularInsertion Inserted
  refine HNNLongitude.identified_insert (AnnularCut.cut j emb d hd con inj) (a.comp E.symm.toMonoidHom) (b.comp E.symm.toMonoidHom) u ?_ ?_
  · intro w
    have hw := AnnularCut.cut_inclusion j emb d hd con inj w
    change b (E.symm _) = a (E.symm _)
    rw [←hw, E.symm_apply_apply]
    exact v w
  · have ht := AnnularCut.stable_letter j emb d hd con inj
    change b (E.symm _) = a (E.symm _)*u
    rw [←ht, E.symm_apply_apply]
    exact t
end Abstract

/-- In the HNN coordinates of the actual parameter surface, the push-off
after surgery fixes the old cut-vertex homomorphism and inserts the inverse
preferred framed parallel on the right of the former stable letter. -/
theorem section_hnn :
    ∃ (lead : Path q (entry c s 1)) (hq : q ∈ access c s),
      AnnularInsertion J iJ s.d s.hd.le wide essential
        ((left L K).comp ((oldMark c s D h 1 lead).symm.toMonoidHom.comp (onLoops oldS q)))
        ((normalMark c s D T h 1 lead hq).toMonoidHom.comp (onLoops newS q))
        (right L K (toCenter s (T.constantLongitude 1),1))⁻¹ := by
  obtain ⟨other,lead,tail,miss,ha,hb,letter⟩ := AnnularCutTraversal.itinerary c s wide
  have hq : q ∈ access c s := by
    change J (1,-s.d-1)∈access c s
    exact other.source ▸ miss 0
  have hr : z₀ ∈ access c s := other.target ▸ miss 1
  refine ⟨lead,hq,?_⟩
  apply assemble
  · intro v
    have outside (y : (P).U) : (into (P).U) y ∈ access c s := by
      intro inA
      by_contra! below
      have hy : |(c.annulus y.val).2|<s.d := below
      exact y.property ⟨c.annulus y.val,⟨mem_univ _,(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩,c.annulus.left_inv inA⟩
    have stay := uncrossed c s D T h hq (into (P).U) outside (x:=(P).center) (Path.refl q)
      (fun _ => hq) v
    change pushoutMark c s D h 1 lead ((rebase _) _) = _
    exact (congrArg (pushoutMark c s D h 1 lead) stay).trans ((common_presentation c s D h 1 lead).1 _)
  · rw [letter]
    change pushoutMark c s D h 1 lead (rebase (nextTrack c s D T h hq) _) = _
    rw [next_basing]
    refine (congrArg (pushoutMark c s D h 1 lead) (bridging_cycle c s D T h 1 lead tail other hq hr ha hb miss).2).trans ?_
    rw [map_mul, map_inv (pushoutMark c s D h 1 lead) (inserted c s D T h 1 lead)]
    exact congrArg₂ (·*·) ((common_presentation c s D h 1 lead).1 _)
      (congrArg Inv.inv ((common_presentation c s D h 1 lead).2 (T.constantLongitude 1)))

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.section_hnn
