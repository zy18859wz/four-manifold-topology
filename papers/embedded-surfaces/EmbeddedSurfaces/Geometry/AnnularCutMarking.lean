import EmbeddedSurfaces.Geometry.AnnularCutCover

/-! Exact basing of an annular cut. The positive boundary generator
recovers the core at any prescribed access, and the stable letter returns
from the upper bank through the annulus. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.AnnularCut
open RimIncidence Rim.RoofStep
variable {X : Type} [TopologicalSpace X] [T2Space X] (j : C(Rim.Annulus,X))
    (emb : IsOpenEmbedding j) (d : ℝ) (hd : 0≤d) (conn : IsPathConnected (removed j d)ᶜ)
variable (essential : Injective (onLoops (core j) 1))
local notation "P" => cover j emb d hd conn
local notation "C" => cut j emb d hd conn essential
private theorem core_side :
    (P).fromV () ((angular j emb d hd conn).symm (.ofAdd 1))=
      mapBasedLoops (core j) ((P).connectingPath () false) ((winding 1).symm (.ofAdd 1)) := by
  let i := emb.isEmbedding.toHomeomorph
  let hz : C(Circle,Rim.Annulus) := (ContinuousMap.id _).prodMk (.const _ 0)
  let q : C(Circle,range j) := (i : C(Rim.Annulus,range j)).comp hz
  let w := (winding (1:Circle)).symm (.ofAdd 1)
  have ang : angular j emb d hd conn (onLoops q 1 w)=.ofAdd 1 := by
    change winding 1 (onLoops ContinuousMap.fst _ ((loopEquiv i.toHomotopyEquiv (1,0)).symm (onLoops q 1 w)))=_
    rw [show onLoops q 1 w=(loopEquiv i.toHomotopyEquiv (1,0)) (onLoops hz 1 w) from onLoops_comp hz (i : C(Rim.Annulus,range j)) 1 w,
      MulEquiv.symm_apply_apply]
    change winding 1 (onLoops ContinuousMap.fst (hz 1) (onLoops hz 1 w))=_
    rw [←onLoops_comp]
    have eqn : onLoops (ContinuousMap.fst.comp hz) 1 w=w := by
      generalize w=v
      obtain ⟨⟨v⟩⟩ := v
      induction v using Path.Homotopic.Quotient.ind with | mk a => rfl
    rw [eqn]; exact (winding _).apply_symm_apply _
  rw [show (angular j emb d hd conn).symm (.ofAdd 1)=onLoops q 1 w from (MulEquiv.symm_apply_eq _).mpr ang.symm]
  change mapBasedLoops (into (range j)) ((P).connectingPath () false) (onLoops q 1 w)=_
  rw [←Based.based_refl q 1 w,Based.compose]; simp only [map_refl,Path.Homotopic.Quotient.trans_refl]; rfl

variable {q : X} (p : Path q (core j 1))
/-- The input path goes to the oriented core. Retrace the preferred
van Kampen leg to get a marked comparison with the actual cut group. -/
def baseChange : Loops X (P).basepoint ≃* Loops X q :=
  rebase (_root_.Quotient.out ((.mk p : Arrow _ _) ▷ ((P).connectingPath () false).symm))

def basedPresentation : Loops X q ≃* (C).extension :=
  (baseChange j emb d hd conn p).symm.trans (presentation j emb d hd conn essential)

theorem based_core :
    basedPresentation j emb d hd conn essential p (rebase p (meridian (core j) 1))=
      HNNExtension.of (C).plus := by
  have eqn : baseChange j emb d hd conn p ((P).fromU (C).plus)=rebase p (meridian (core j) 1) := by
    rw [show (P).fromU (C).plus=_ from AnnularHNN.positive_boundary (P) rfl _ _ _,core_side]
    let leg := (P).connectingPath () false
    let path := (.mk p : Arrow _ _) ▷ leg.symm
    apply toPathClass_injective
    change (Path.Homotopic.Quotient.mk (_root_.Quotient.out path)) ▷ (leg ▷ _ ▷ leg.symm) ▷ (Path.Homotopic.Quotient.mk (_root_.Quotient.out path)).symm =
      (.mk p : Arrow _ _) ▷ _ ▷ (.mk p : Arrow _ _).symm
    rw [show Path.Homotopic.Quotient.mk (_root_.Quotient.out path)=path from _root_.Quotient.out_eq path]
    simp [path,Path.Homotopic.Quotient.trans_assoc]
    rfl
  change presentation j emb d hd conn essential ((baseChange j emb d hd conn p).symm _)=_
  rw [←eqn,MulEquiv.symm_apply_apply,cut_inclusion]

end EmbeddedSurfaces.Geometry.AnnularCut
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.basedPresentation
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.based_core
