import EmbeddedSurfaces.Geometry.AnnularCutMarking
import EmbeddedSurfaces.Geometry.RimGeometricHNN
import EmbeddedSurfaces.Geometry.RimSourceSlope

/-! The positive HNN boundary and the geometric rim slope in a common
basing. A freely chosen angular access loop can wind, but conjugation
inside the annular side fixes its positive generator. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 250000
namespace EmbeddedSurfaces.Geometry.AnnularCut
open RimIncidence Rim.RoofStep
variable {X : Type} [TopologicalSpace X] [T2Space X] (j : C(Rim.Annulus,X)) (emb : IsOpenEmbedding j)
  (d : ℝ) (hd : 0≤d) (conn : IsPathConnected (removed j d)ᶜ) (inj : Injective (onLoops (core j) 1))
local notation "P" => cover j emb d hd conn
local notation "C" => cut j emb d hd conn inj

private theorem same_transport {V : Type} [TopologicalSpace V] {x y : V} (p r : Arrow x y) (u : Loops V y)
    (comm : ∀ v : Loops V y, v*u=u*v) :
    p ▷ toPathClass u ▷ p.symm=r ▷ toPathClass u ▷ r.symm := by
  have eqn := congrArg toPathClass (comm (toLoop (r.symm ▷ p)))
  simp only [toPathClass_mul,toPathClass_toLoop] at eqn
  calc
    _ = r ▷ ((r.symm ▷ p) ▷ toPathClass u) ▷ p.symm := by simp [Path.Homotopic.Quotient.trans_assoc]
    _ = r ▷ (toPathClass u ▷ r.symm ▷ p) ▷ p.symm := by rw [eqn]
    _ = _ := by simp [Path.Homotopic.Quotient.trans_assoc]

/-- Any path to the positive core entirely within the annular side gives
the same geometric generator in the unchanged preferred HNN coordinates. -/
theorem core_inside (p : Path (P).basepoint (core j 1)) (stay : ∀ t,p t∈range j) :
    (presentation j emb d hd conn inj) (rebase p (meridian (core j) 1))=HNNExtension.of (φ:=(C).glue) (C).plus := by
  let inc:=into (range j)
  let i:=emb.isEmbedding.toHomeomorph
  let hz : C(Circle,Rim.Annulus) := (ContinuousMap.id _).prodMk (.const _ 0)
  let v : C(Circle,range j) := (i:C(Rim.Annulus,range j)).comp hz
  let w:=(winding (1:Circle)).symm (.ofAdd 1)
  let u := onLoops v 1 w
  have mu : (angular j emb d hd conn).symm (.ofAdd 1)=u := by
    apply (angular j emb d hd conn).injective
    rw [MulEquiv.apply_symm_apply]
    change _=winding 1 (onLoops ContinuousMap.fst _ ((loopEquiv i.toHomotopyEquiv (1,0)).symm (onLoops v 1 w)))
    rw [show onLoops v 1 w=(loopEquiv i.toHomotopyEquiv (1,0)) (onLoops hz 1 w) from onLoops_comp ..,
      MulEquiv.symm_apply_apply]
    change _=winding 1 (onLoops ContinuousMap.fst (hz 1) (onLoops hz 1 w))
    rw [←onLoops_comp]
    have iden : onLoops (ContinuousMap.fst.comp hz) 1 w=w := by
      generalize w=a
      obtain ⟨⟨a⟩⟩:=a
      induction a using Path.Homotopic.Quotient.ind with | mk a=>rfl
    rw [iden]; exact ((winding 1).apply_symm_apply _).symm
  let r := ((P).rightPath () false).symm
  let a₀ : range j := ⟨(P).basepoint,p.source ▸ stay 0⟩
  let b : Path a₀ (v 1) :=
    { toFun t:=⟨p t,stay t⟩
      continuous_toFun:=p.continuous.subtype_mk _
      source':=Subtype.ext p.source
      target':=Subtype.ext p.target }
  have e := same_transport (.mk b) r u (fun a => (angular j emb d hd conn).injective (by rw [map_mul,map_mul,mul_comm]))
  have basal : ((P).leftPath () false).map (into (P).U)=.refl (P).basepoint := by
    change (Transport.normalizedPathClass (P).center (P).center).map (into (P).U)=_
    rw [Transport.normalizedPathClass_self,map_refl]; rfl
  have leg : (P).connectingPath () false = r.map inc := by
    unfold StarCover.connectingPath
    rw [basal,Path.Homotopic.Quotient.refl_trans,map_rev]; rfl
  have bc : (.mk b : Arrow _ _).map inc=.mk p := rfl
  have uu : (toPathClass u).map inc=toPathClass (meridian (core j) 1) := by
    change toPathClass (onLoops inc (v 1) (onLoops v 1 w))=toPathClass (onLoops (core j) 1 w)
    rw [←onLoops_comp]
    rfl
  rw [←cut_inclusion j emb d hd conn inj]
  apply congrArg
  rw [show (P).fromU (C).plus=_ from AnnularHNN.positive_boundary (P) rfl _ _ _,mu]
  apply toPathClass_injective
  have eqn:=congrArg (fun a => a.map inc) e
  simp only [map_trans,map_rev,bc,uu] at eqn
  rw [←leg] at eqn
  change (.mk p : Arrow _ _) ▷ toPathClass (meridian (core j) 1) ▷ (.mk p : Arrow _ _).symm=
    (P).connectingPath () false ▷ (toPathClass u).map inc ▷ ((P).connectingPath () false).symm
  rw [uu]; exact eqn

/-- The positive boundary as a loop in the original surface group. -/
def positiveCore : Loops X (P).basepoint :=
  HNNLongitude.curve (C) (presentation j emb d hd conn inj)

theorem positiveCore_inside (p : Path (P).basepoint (core j 1)) (stay : ∀t,p t∈range j) :
    rebase p (meridian (core j) 1)=positiveCore j emb d hd conn inj :=
  ((presentation j emb d hd conn inj).eq_symm_apply).mpr (core_inside j emb d hd conn inj p stay)

end EmbeddedSurfaces.Geometry.AnnularCut
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.core_inside

namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
set_option backward.isDefEq.respectTransparency false
open FramedTube RimIncidence Cutoff RoofStep Amalgam Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local notation "J" => annulusSource c
local notation "emb" => AnnularCutTraversal.embedding c
variable (conn : IsPathConnected (AnnularCut.removed (annulusSource c) s.d)ᶜ) (inj : Injective (onLoops (AnnularCut.core (annulusSource c)) 1))
local notation "P" => AnnularCutTraversal.diagram c s conn
local notation "q" => (P).basepoint
local notation "ι" => AnnularCut.presentation J emb s.d s.hd.le conn inj
local notation "C" => AnnularCut.cut J emb s.d s.hd.le conn inj

theorem reference_in_annulus {x : F.surface.carrier} (lead : Path x (entry c s 1))
    (inside : ∀ t,lead t ∈ range J) (t : unitInterval) :
    sourceReference c s 1 lead t∈range J := by
  unfold sourceReference
  rw [Path.trans_apply]; split
  · rw [Path.trans_apply]; split
    · apply inside
    · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- Equality of the actual oriented section slope with the HNN positive
edge at the access used for the local replacement. -/
theorem source_hnn_core (lead : Path q (entry c s 1)) (stay : ∀t,lead t∈range J) :
    sourceSlope c s («q»:=q) 1 lead=AnnularCut.positiveCore J emb s.d s.hd.le conn inj := by
  have h := AnnularCut.positiveCore_inside J emb s.d s.hd.le conn inj (sourceReference c s 1 lead) (reference_in_annulus c s lead stay)
  refine (congrArg (rebase (sourceReference c s 1 lead)) ?_).trans h
  rw [meridian,show (winding (1:Circle)).symm (.ofAdd 1)=toLoop (.mk turn) from (MulEquiv.symm_apply_eq _).mpr winding_turn.symm]
  rfl

variable (D : ProductTube F.parametrization) (h : Aligned c s D)
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "L" => oldEdge c s
local notation "K" => RimSurgery.knotEdge (meridian s.normalCircle 1)

theorem old_positive_boundary (lead : Path q (entry c s 1)) (stay : ∀t,lead t∈range J) :
    (oldMark c s D h 1 lead).symm (onLoops oldS q (AnnularCut.positiveCore J emb s.d s.hd.le conn inj))=oldSlope c s := by
  rw [←source_hnn_core c s conn inj lead stay]
  exact (MulEquiv.symm_apply_eq _).mpr (pushes_slope c s D h 1 lead).symm

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.source_hnn_core
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.old_positive_boundary

namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
set_option backward.isDefEq.respectTransparency false
open FramedTube RimIncidence Cutoff RoofStep Amalgam Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "J" => annulusSource c
local notation "emb" => AnnularCutTraversal.embedding c
local notation "L" => oldEdge c s
local notation "K" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "newS" => (nextTube c s D T h).unitSection (ContinuousMap.const _ 1)
variable (conn : IsPathConnected (range (AnnularCut.core (annulusSource c)))ᶜ)
  (essential : Injective (onLoops (AnnularCut.core (annulusSource c)) 1))
local notation "wide" => AnnularCut.thick_connected J emb s.d s.hd.le conn
local notation "P" => AnnularCutTraversal.diagram c s wide
local notation "q" => (P).basepoint
local notation "ι" => AnnularCut.presentation J emb s.d s.hd.le wide essential
local notation "C" => AnnularCut.cut J emb s.d s.hd.le wide essential

/-- In a single marking, the geometric section maps preserve the vertex,
the old edge carries the geometric positive slope and the returning
letter acquires the inverse geometric longitude on its right. -/
theorem section_hnn_positive_access :
    ∃ (lead : Path q (entry c s 1)) (hq : q∈access c s),
      (∀ t,lead t∈range J) ∧ (∀ t,lead t∈access c s) ∧
      sourceSlope c s («q»:=q) 1 lead=AnnularCut.positiveCore J emb s.d s.hd.le wide essential ∧
      (oldMark c s D h 1 lead).symm (onLoops oldS q (AnnularCut.positiveCore J emb s.d s.hd.le wide essential))=oldSlope c s ∧
      AnnularInsertion J emb s.d s.hd.le wide essential
        ((left L K).comp ((oldMark c s D h 1 lead).symm.toMonoidHom.comp (onLoops oldS q)))
        ((normalMark c s D T h 1 lead hq).toMonoidHom.comp (onLoops newS q))
        (right L K (toCenter s (T.constantLongitude 1),1))⁻¹ := by
  obtain ⟨other,lead,tail,inside,miss,ha,hb,letter⟩ := AnnularCutTraversal.itinerary_inside c s wide
  have hq : q∈access c s := by
    change J (1,-s.d-1)∈access c s
    exact other.source ▸ miss 0
  have hr : J (1,s.d+1)∈access c s := other.target ▸ miss 1
  refine ⟨lead,hq,inside,ha,source_hnn_core c s wide essential lead inside,old_positive_boundary c s wide essential D h lead inside,?_⟩
  let f := (left L K).comp ((oldMark c s D h 1 lead).symm.toMonoidHom.comp (onLoops oldS q))
  let g := (normalMark c s D T h 1 lead hq).toMonoidHom.comp (onLoops newS q)
  let l := (right L K (toCenter s (T.constantLongitude 1),1))⁻¹
  apply HNNLongitude.identified_insert (C) (f.comp (ι).symm.toMonoidHom) (g.comp (ι).symm.toMonoidHom) l
  · intro v
    change g ((ι).symm _) = f ((ι).symm _)
    rw [←AnnularCut.cut_inclusion J emb s.d s.hd.le wide essential v,MulEquiv.symm_apply_apply]
    have outside (y : (P).U) : (into (P).U) y∈access c s := by
      intro inA
      by_contra! below
      have hy : |(c.annulus y.val).2|<s.d := below
      exact y.property ⟨c.annulus y.val,⟨mem_univ _,(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩,c.annulus.left_inv inA⟩
    have stay := uncrossed c s D T h hq (into (P).U) outside (x:=(P).center) (Path.refl q) (fun _ => hq) v
    change pushoutMark c s D h 1 lead ((rebase _) _) = _
    exact (congrArg (pushoutMark c s D h 1 lead) stay).trans ((common_presentation c s D h 1 lead).1 _)
  · change g ((ι).symm _) = f ((ι).symm _)*l
    rw [←AnnularCut.stable_letter J emb s.d s.hd.le wide essential,MulEquiv.symm_apply_apply,letter]
    change pushoutMark c s D h 1 lead (rebase (nextTrack c s D T h hq) _) = _
    let w : Loops _ q := (toLoop ((.mk (route c s 1 lead tail) : Arrow q (J (1,s.d+1))) ▷ (.mk other : Arrow q (J (1,s.d+1))).symm))⁻¹
    refine (congrArg (pushoutMark c s D h 1 lead) (next_basing c s D T h hq w)).trans ?_
    refine (congrArg (pushoutMark c s D h 1 lead) (bridging_cycle c s D T h 1 lead tail other hq hr ha hb miss).2).trans ?_
    rw [map_mul,map_inv (pushoutMark c s D h 1 lead) (inserted c s D T h 1 lead)]
    exact congrArg₂ (·*·) ((common_presentation c s D h 1 lead).1 _)
      (congrArg Inv.inv ((common_presentation c s D h 1 lead).2 (T.constantLongitude 1)))

/-- The common marked insertion independently of its two access-containment certificates. -/
theorem section_hnn_positive :
    ∃ (lead : Path q (entry c s 1)) (hq : q∈access c s),
      sourceSlope c s («q»:=q) 1 lead=AnnularCut.positiveCore J emb s.d s.hd.le wide essential ∧
      (oldMark c s D h 1 lead).symm (onLoops oldS q (AnnularCut.positiveCore J emb s.d s.hd.le wide essential))=oldSlope c s ∧
      AnnularInsertion J emb s.d s.hd.le wide essential
        ((left L K).comp ((oldMark c s D h 1 lead).symm.toMonoidHom.comp (onLoops oldS q)))
        ((normalMark c s D T h 1 lead hq).toMonoidHom.comp (onLoops newS q))
        (right L K (toCenter s (T.constantLongitude 1),1))⁻¹ := by
  obtain ⟨lead,hq,_,_,src,edge,step⟩ := section_hnn_positive_access c s D T h conn essential
  exact ⟨lead,hq,src,edge,step⟩

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.section_hnn_positive

#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.section_hnn_positive_access
