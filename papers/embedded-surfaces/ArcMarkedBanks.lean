import IntrinsicCutSite

/-! Actual unit angular loops at the two banks of the annulus, in the
fundamental group of the cut complement with the specified access paths. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
namespace EmbeddedSurfaces.Geometry.ArcMarkedBanks
open RimIncidence Rim.RoofStep AnnularCut
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (j : C(Rim.Annulus,Y)) (emb : IsOpenEmbedding j)
    (d : ℝ) (hd : 0≤d) (conn : IsPathConnected (removed j d)ᶜ)
local notation "P" => cover j emb d hd conn
def height (d : ℝ) (b : Bool) : ℝ := if b then d+1 else -d-1

private theorem in_bank (b : Bool) (z : Circle) : j (z,height d b)∈(P).E () b := by
  cases b with
  | false => exact ⟨(z,⟨-d-1,by change -d-1< -d; linarith⟩),rfl⟩
  | true => exact ⟨(z,⟨d+1,by change d<d+1; linarith⟩),rfl⟩

def circle (b : Bool) : C(Circle,(P).E () b) :=
  ⟨fun z=>⟨j (z,height d b),in_bank j emb d hd conn b z⟩,
    (j.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

def bankTurn (b : Bool) : (P).OverlapGroup () b := by
  cases b <;> exact meridian (circle j emb d hd conn _) 1

private def coreMap : C(Circle,(P).V ()) :=
  (emb.isEmbedding.toHomeomorph : C(Rim.Annulus,range j)).comp ((ContinuousMap.id _).prodMk (.const _ 0))

private theorem core_winding :
    angular j emb d hd conn (meridian (coreMap j emb d hd conn) 1)=.ofAdd 1 := by
  let e:=emb.isEmbedding.toHomeomorph
  let hz : C(Circle,Rim.Annulus) := (ContinuousMap.id _).prodMk (.const _ 0)
  let u:=(winding (1:Circle)).symm (.ofAdd 1)
  change winding 1 (onLoops ContinuousMap.fst _ ((loopEquiv e.toHomotopyEquiv (1,0)).symm
    (onLoops ((e:C(Rim.Annulus,range j)).comp hz) 1 u)))=_
  have mapped : onLoops ((e:C(Rim.Annulus,range j)).comp hz) 1 u=
      (loopEquiv e.toHomotopyEquiv (1,0)) (onLoops hz 1 u) := onLoops_comp .. 
  rw [mapped,MulEquiv.symm_apply_apply]
  change winding 1 (onLoops ContinuousMap.fst (hz 1) (onLoops hz 1 u))=_
  rw [←onLoops_comp]
  have same : onLoops (ContinuousMap.fst.comp hz) 1 u=u := by
    generalize u=w
    obtain ⟨⟨z⟩⟩:=w
    induction z using Path.Homotopic.Quotient.ind with | mk a=>rfl
  rw [same]; exact (winding _).apply_symm_apply _

private def slide (b : Bool) : (coreMap j emb d hd conn).Homotopy
    (((P).rightInclusion () b).comp (circle j emb d hd conn b)) where
  toFun w:=emb.isEmbedding.toHomeomorph (w.2,w.1.val*height d b)
  continuous_toFun:=emb.isEmbedding.toHomeomorph.continuous.comp (continuous_snd.prodMk (by fun_prop))
  map_zero_left z:=Subtype.ext (by change j (z,(0:ℝ)*height d b)=_; rw [zero_mul]; rfl)
  map_one_left z:=Subtype.ext (by change j (z,(1:ℝ)*height d b)=_; rw [one_mul]; rfl)

/-- Both physically parametrized bank turns have winding +1 in the annulus. -/
theorem winding_on_bank (b : Bool) :
    angular j emb d hd conn ((P).right () b (bankTurn j emb d hd conn b))=.ofAdd 1 := by
  let w:=(winding (1:Circle)).symm (.ofAdd 1)
  have gen (b : Bool) :
      mapBasedLoops (((P).rightInclusion () b).comp (circle j emb d hd conn b))
        (.mk ((slide j emb d hd conn b).evalAt 1)) w=meridian (coreMap j emb d hd conn) 1 := by
    have eqn:=Based.homotopy (slide j emb d hd conn b) 1 (.mk ((slide j emb d hd conn b).evalAt 1)) w
    change _=onLoops (coreMap j emb d hd conn) 1 w
    simpa only [Path.Homotopic.Quotient.trans_symm,Based.based_refl] using eqn.symm
  apply Eq.trans (b:=angular j emb d hd conn (meridian (coreMap j emb d hd conn) 1)) _ (core_winding ..)
  apply congrArg
  cases b with
  | false =>
    change mapBasedLoops ((P).rightInclusion () false) ((P).rightPath () false) (onLoops (circle j emb d hd conn false) 1 w)=_
    rw [←Based.based_refl (circle j emb d hd conn false)]
    refine (Based.compose (circle j emb d hd conn false) ((P).rightInclusion () false) (.refl _) ((P).rightPath () false) w).trans ?_
    simp only [map_refl,Path.Homotopic.Quotient.trans_refl]
    exact gen false
  | true =>
    change mapBasedLoops ((P).rightInclusion () true) ((P).rightPath () true) (onLoops (circle j emb d hd conn true) 1 w)=_
    rw [←Based.based_refl (circle j emb d hd conn true)]
    refine (Based.compose (circle j emb d hd conn true) ((P).rightInclusion () true) (.refl _) ((P).rightPath () true) w).trans ?_
    simp only [map_refl,Path.Homotopic.Quotient.trans_refl]
    exact gen true

variable (essential : Injective (onLoops (core j) 1))
local notation "C" => cut j emb d hd conn essential
/-- The positive and negative generators use the very same orientation
of the two geometric bank circles in the cut space. -/
theorem cut_boundaries :
    (C).plus=(P).left () false (bankTurn j emb d hd conn false) ∧
    (C).minus=(P).left () true (bankTurn j emb d hd conn true) := by
  have one (b : Bool) :
      (MulEquiv.ofBijective ((P).right () b) ((bank_isomorphisms j emb d hd conn b))).symm
        ((angular j emb d hd conn).symm (.ofAdd 1))=bankTurn j emb d hd conn b := by
    apply (MulEquiv.symm_apply_eq _).mpr
    apply (MulEquiv.symm_apply_eq _).mpr
    exact (winding_on_bank j emb d hd conn b).symm
  exact ⟨congrArg ((P).left () false) (one false),congrArg ((P).left () true) (one true)⟩
end EmbeddedSurfaces.Geometry.ArcMarkedBanks
#print axioms EmbeddedSurfaces.Geometry.ArcMarkedBanks.winding_on_bank
#print axioms EmbeddedSurfaces.Geometry.ArcMarkedBanks.cut_boundaries
