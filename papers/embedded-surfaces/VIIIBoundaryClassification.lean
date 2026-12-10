import Batteries.Tactic.OpenPrivate
import VIIISurfaceInputs
import EmbeddedSurfaces.Geometry.RimVerticalMeridianRound
import EmbeddedSurfaces.Geometry.SeedOddSeamOrder

/-! Compare the two boundary parametrizations after an unparametrized
classification. The source circle admits a retraction on the original
surface. The two model turns agree in abelianization of the compact page. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.SurfaceBanks
open Labels Seed Seed.ProductMarking Seed.PageBoundary Seed.FillChain Seed.FillTransport
open Rim RimIncidence Rim.History Rim.History.SpanningArc Rim.History.ArcMarked
open Rim.RoofStep Rim.DisjointMeridian OAI.AlgebraicTopology.VanKampen

private def parametrization {X : Type} [TopologicalSpace X] (a b : C(Circle,X))
    (ea : IsEmbedding a) (eb : IsEmbedding b) (h : range a=range b) : Circle ≃ₜ Circle :=
  (ea.toHomeomorph.trans (Homeomorph.setCongr h)).trans eb.toHomeomorph.symm
private theorem parametrization_apply {X : Type} [TopologicalSpace X] (a b : C(Circle,X))
    (ea : IsEmbedding a) (eb : IsEmbedding b) (h : range a=range b) (z : Circle) :
    b (parametrization a b ea eb h z)=a z :=
  congrArg Subtype.val (eb.toHomeomorph.apply_symm_apply ⟨a z,h ▸ mem_range_self z⟩)

theorem readout {g : ℕ} (hg : 0<g)
    (trans : SurfaceGenerators.ImageTransitive (closedSurface g hg))
    (c : C(Circle,surface g)) (emb : IsEmbedding c) (conn : IsConnected (range c)ᶜ) :
    ∃ f : C(surface g,Circle),∀ z,f (c z)=z := by
  let i : Fin g:=⟨0,hg⟩
  let a:=Cycles.holeCycle i
  have eqn : a=curve (first hg):=by simp [curve,first,a,i]
  let ea: IsEmbedding a:=(hole_embedding i).isEmbedding
  obtain ⟨φ,image⟩ := trans (Isotopy.image (S:=closedSurface g hg) a ea)
    (Isotopy.image (S:=closedSurface g hg) c emb) (show IsConnected (range a)ᶜ by rw [eqn]; exact nonseparating _) conn
  let f : surface g ≃ₜ surface g:=φ.val
  let b: C(Circle,surface g):=⟨fun z=>f (a z),f.continuous.comp a.continuous⟩
  have hb : range b=range c:= (range_comp f a).trans image
  let e:=parametrization b c (φ.val.isEmbedding.comp ea) emb hb
  refine ⟨(e:C(_,_)).comp ((Cycles.horizontal i).comp (⟨f.symm,f.symm.continuous⟩ : C(surface g,surface g))),?_⟩
  intro z; obtain ⟨v,rfl⟩:=e.surjective z
  rw [parametrization_apply]
  change e (Cycles.horizontal i (φ.val.symm (φ.val (a v))))=e v
  rw [Homeomorph.symm_apply_apply,Cycles.horizontal_hole_self]

open private bank_mem from SpanningArcClassification
variable {X : Type} [TopologicalSpace X] (j : C(Annulus,X)) (emb : IsOpenEmbedding j) (d : ℝ)
def bankCircle (b : Bool) : C(Circle,AnnularCut.Compact.body j d) :=
  ⟨fun z=>⟨_,bank_mem j emb d b z⟩,(j.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
theorem bank_embedded (b : Bool) : IsEmbedding (bankCircle j emb d b) :=
  (IsEmbedding.subtypeVal.of_comp_iff).mp (emb.isEmbedding.comp (isEmbedding_prodMkLeft _))

private def read_bank (f : C(X,Circle)) (hf : ∀ z,f (AnnularCut.core j z)=z) (b : Bool) :
    ((f.restrict (AnnularCut.Compact.body j d)).comp (bankCircle j emb d b)).Homotopy (.id Circle) where
  toFun w:=f (j (w.2,(1-w.1.val)*ArcMarkedBanks.height d b))
  continuous_toFun:=by fun_prop
  map_zero_left:=by intro z; simp [bankCircle,ArcMarkedBanks.height]
  map_one_left:=by intro z; simpa [AnnularCut.core] using hf z

private def angle (_r : ℕ) (b : Bool) : Circle ≃ₜ Seed.BoundaryCircles.Clock :=
  if b then angleEquiv.symm else VerticalSourceCore.oddAngle
private def component (r : ℕ) (b : Bool) : Seed.CircuitIndex.Color (2*r+1) :=
  if b then 0 else VerticalAnnuli.second r

def model (r : ℕ) (b : Bool) : C(Circle,Page (2*r+1)) :=
  ⟨fun z=>(VerticalAnnuli.boundary _ (by omega) (component r b,angle r b z)).val,by fun_prop⟩
theorem model_embedded (r : ℕ) (b : Bool) : IsEmbedding (model r b) :=
  IsEmbedding.subtypeVal.comp ((VerticalAnnuli.boundary _ _).isEmbedding.comp
    ((isEmbedding_prodMkRight (component r b)).comp (angle r b).isEmbedding))

open private angle_odd clock_turn from EmbeddedSurfaces.Geometry.SeedVerticalSourceCore
private theorem negative (r : ℕ) (t : I) : model r false (Cutoff.turn t)=OddBoundaryWord.lap r t := by
  change (VerticalAnnuli.boundary _ _ (VerticalAnnuli.second r,VerticalSourceCore.oddAngle _)).val=_
  rw [VerticalSourceCore.exceptional_circle,angle_odd,OddBoundaryWord.lap_angle]
private theorem positive (r : ℕ) (t : I) : model r true (Cutoff.turn t)=mainLap r t := by
  change (VerticalAnnuli.boundary _ _ (0,angleEquiv.symm (Cutoff.turn t))).val=(MainBoundaryTurn.onceAround _ _ t).val
  rw [clock_turn,MainBoundaryTurn.angle]

/-- The integer degree is read at the fixed basepoint 1, with an arbitrary
access to the possibly different image of 1. -/
def signedDegree (f : C(Circle,Circle)) : Zc :=
  winding 1 (rebase (PathConnectedSpace.somePath 1 (f 1)) (meridian f 1))
private theorem degree_congr {f h : C(Circle,Circle)} (iso : f.Homotopic h) :
    signedDegree f=signedDegree h := VerticalMeridian.homotopic_value (winding 1).toMonoidHom _ _ iso

private def reader {Z : Type} [TopologicalSpace Z] (Q : C(Z,Circle)) (x : Z) : Loops Z x →* Zc :=
  ((winding 1).toMonoidHom.comp (rebase (PathConnectedSpace.somePath 1 (Q x))).toMonoidHom).comp (onLoops Q x)

private theorem read_turn {Z : Type} [TopologicalSpace Z] (Q : C(Z,Circle)) (c : C(Circle,Z))
    {x y : Z} (p : Path x x) (a : Path y x) (along : ∀t,c (Cutoff.turn t)=p t) :
    reader Q y (rebase a (toLoop (.mk p)))=signedDegree (Q.comp c) := by
  have bx : c 1=x := by simpa using (along 0).trans p.source
  subst x
  have eqn : Cutoff.turn.map c.continuous=p:=Path.ext (funext along)
  subst p
  have ct : toLoop (.mk (Cutoff.turn.map c.continuous))=meridian c 1 := by
    unfold meridian
    rw [←Cutoff.winding_turn,MulEquiv.symm_apply_apply]
    rfl
  rw [ct]
  let b:=PathConnectedSpace.somePath 1 (Q y)
  let m:=meridian (Q.comp c) 1
  have co : onLoops Q _ (meridian c 1)=m := (onLoops_comp ..).symm
  change winding 1 (rebase b (onLoops Q y (rebase a (meridian c 1))))=_
  rw [rebase_naturality,co]
  have joined : rebase b (rebase (a.map Q.continuous) m)=rebase (b.trans (a.map Q.continuous)) m := by
    apply toPathClass_injective
    simp [rebase,DisjointMeridian.atStart,Path.Homotopic.Quotient.trans_assoc]
  rw [joined]
  exact VerticalMeridian.homotopic_value (f:=Q.comp c) (g:=Q.comp c) (winding 1).toMonoidHom (b.trans (a.map Q.continuous)) (PathConnectedSpace.somePath 1 ((Q.comp c) 1)) (Homotopic.refl _)

open private abelian_handles from EmbeddedSurfaces.Geometry.SeedOddSeamOrder
open private mainLap_class from ArcMarkedComparison
theorem model_degrees (r : ℕ) (Q : C(Page (2*r+1),Circle)) :
    signedDegree (Q.comp (model r false))=signedDegree (Q.comp (model r true)) := by
  let χ:=reader Q (south (2*r+1))
  obtain ⟨h,k⟩:=SeamLongitudes.odd_eval r χ _ (fun i=>rfl)
  rw [abelian_handles,one_mul,map_inv,inv_inj] at h
  have neg:=read_turn Q _ _ (OddAccess.beta r) (negative r)
  have pos:=read_turn Q _ _ (Path.refl (south _)) (positive r)
  rw [←VerticalSourceCore.exceptional_access] at neg
  have ma : toLoop (.mk (mainLap r))=SeamLongitudes.main (2*r+1) (by omega) := by
    apply toPathClass_injective; exact (mainLap_class r).symm
  rw [ma] at pos
  have self (w : Loops (Page (2*r+1)) (south _)) : rebase (Path.refl _) w=w := by
    apply toPathClass_injective; simp [rebase,DisjointMeridian.atStart]
  rw [self] at pos
  exact neg.symm.trans ((k.trans h.symm).trans pos)


/-- Ordinary classification with the two boundary components labelled as
sets. Neither their parametrizations nor any spanning arc is prescribed. -/
def Unparametrized (S : ClosedOriented 2) : Prop :=
  ∀ (j : C(Annulus,S.carrier)) (emb : IsOpenEmbedding j) (d : ℝ), 0<d →
    IsPathConnected (range (AnnularCut.core j))ᶜ →
    ∃ (r : ℕ) (e : AnnularCut.Compact.body j d ≃ₜ Page (2*r+1)),
      ∀ b,range ((e.symm:C(_,_)).comp (model r b))=range (bankCircle j emb d b)

/-- Compatible reparametrizations of the two boundary components of the
model compact page extend to one self-homeomorphism. The shared degree
can be either sign. -/
def BoundaryExtension : Prop :=
  ∀ (r : ℕ) (u : Bool → Circle ≃ₜ Circle),
    signedDegree (u false:C(_,_))=signedDegree (u true:C(_,_)) →
    ∃ φ : Page (2*r+1) ≃ₜ Page (2*r+1),∀ b z,φ (model r b z)=model r b (u b z)

private theorem body_boundary {X : Type} [TopologicalSpace X] (j : C(Annulus,X))
    (emb : IsOpenEmbedding j) (d : ℝ) (hd : 0<d) (p : AnnularCut.Compact.body j d) :
    (∃ b,p∈range (bankCircle j emb d b)) ↔ p.val ∈ AnnularCut.removed j (d+1) := by
  constructor
  · rintro ⟨b,z,rfl⟩
    refine ⟨(z,ArcMarkedBanks.height d b),⟨mem_univ _,?_⟩,rfl⟩
    change -(d+1) ≤ ArcMarkedBanks.height d b ∧ ArcMarkedBanks.height d b ≤ d+1
    cases b <;> simp only [ArcMarkedBanks.height,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith
  · rintro ⟨⟨z,t⟩,⟨_,lo,hi⟩,eqn⟩
    by_cases h : t= -(d+1)
    · exact ⟨false,z,Subtype.ext (by change j (z,-d-1)=p.val; rw [show -d-1=t by linarith]; exact eqn)⟩
    · have H : t=d+1 := by
        by_contra h'
        exact p.property ⟨(z,t),⟨mem_univ _,lt_of_le_of_ne lo (Ne.symm h),lt_of_le_of_ne hi h'⟩,eqn⟩
      exact ⟨true,z,Subtype.ext (by change j (z,d+1)=p.val; rw [←H]; exact eqn)⟩

private theorem model_boundary (r : ℕ) (p : Page (2*r+1)) :
    p∈perimeter (2*r+1) ↔ ∃ b,p∈range (model r b) := by
  constructor
  · intro hp
    let e:=VerticalAnnuli.boundary (2*r+1) (by omega)
    let s:=(PerimeterArcs.sideEquiv (2*r+1)).symm ⟨p,hp⟩
    obtain ⟨⟨i,a⟩,eqn⟩:=e.surjective s
    have idx : ∃ b, component r b=i := by
      by_cases h : i.val=0
      · exact ⟨true,Fin.ext h.symm⟩
      · have H := i.isLt
        change i.val < 1+(2*r+1)%2 at H
        exact ⟨false,Fin.ext (by change 1=i.val; omega)⟩
    obtain ⟨b,rfl⟩:=idx
    refine ⟨b,(angle r b).symm a,?_⟩
    change (e (_,angle r b ((angle r b).symm a))).val=_
    rw [Homeomorph.apply_symm_apply,eqn]; rfl
  · rintro ⟨b,z,rfl⟩
    exact (PerimeterArcs.sideEquiv _ (VerticalAnnuli.boundary _ _ (component r b,angle r b z))).property

theorem classify {g : ℕ} (hg : 0<g) (trans : SurfaceGenerators.ImageTransitive (closedSurface g hg))
    (unmarked : Unparametrized (closedSurface g hg)) (extend : BoundaryExtension) :
    BoundaryClassification (closedSurface g hg) := by
  intro j emb d hd conn
  obtain ⟨r,e,raw⟩:=unmarked j emb d hd conn
  let c:=bankCircle j emb d
  let a (b : Bool):=(e.symm:C(Page (2*r+1),AnnularCut.Compact.body j d)).comp (model r b)
  let u (b : Bool):=parametrization (a b) (c b) (e.symm.isEmbedding.comp (model_embedded r b))
    (bank_embedded j emb d b) (raw b)
  have ue (b : Bool) (z : Circle) : c b (u b z)=e.symm (model r b z):=parametrization_apply .. 
  obtain ⟨f,hf⟩:=readout hg trans (AnnularCut.core j) (emb.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))) conn.isConnected
  let Q: C(Page (2*r+1),Circle):=(f.restrict (AnnularCut.Compact.body j d)).comp (e.symm:C(Page (2*r+1),AnnularCut.Compact.body j d))
  have comp (b : Bool) : signedDegree (Q.comp (model r b))=signedDegree (u b:C(_,_)) := by
    have eqn : ((f.restrict _).comp (c b)).comp (u b:C(_,_))=Q.comp (model r b) := by
      apply ContinuousMap.ext; intro z; exact congrArg (f.restrict _) (ue b z)
    rw [←eqn]
    apply degree_congr
    have H := (read_bank j emb d f hf b).compContinuousMap (u b : C(Circle,Circle))
    rw [ContinuousMap.id_comp] at H
    exact ⟨H⟩
  obtain ⟨φ,hφ⟩:=extend r u ((comp false).symm.trans ((model_degrees r Q).trans (comp true)))
  let E:=e.trans φ
  have along (b : Bool) (z : Circle) : E (c b z)=model r b z := by
    obtain ⟨w,rfl⟩:=(u b).surjective z
    change φ (e (c b (u b w)))=_
    rw [ue,Homeomorph.apply_symm_apply,hφ]
  refine ⟨r,E,⟨.id _,rfl,rfl,fun t=>(along false (Cutoff.turn t)).trans (negative r t)⟩,
    ⟨.id _,rfl,rfl,fun t=>(along true (Cutoff.turn t)).trans (positive r t)⟩,?_⟩
  intro p
  rw [model_boundary,←body_boundary j emb d hd]
  constructor
  · rintro ⟨b,z,h⟩; exact ⟨b,z,E.injective ((along b z).trans h)⟩
  · rintro ⟨b,z,rfl⟩; exact ⟨b,z,(along b z).symm⟩

end EmbeddedSurfaces.Geometry.SurfaceBanks
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.readout
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.model_degrees
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.classify
