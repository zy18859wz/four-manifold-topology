import VIIIBoundaryInterpolation
import VIIISpanningCut
import Batteries.Tactic.OpenPrivate

/-! Extend boundary parametrizations over a compact space with two
disjoint collars, retaining only a single orientation-reversing witness. -/
noncomputable section
open Function Set Topology ContinuousMap
open scoped unitInterval
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceBanks
open private paste from VIIISpanningCut
open private power_degree canonical dir_degree isoDegree from VIIIBoundaryInterpolation
open Seed.ProductMarking RimIncidence MeridianBoundary.Normalized

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
abbrev ClosedAnnulus := I×Circle
def outerBand (j : C(ClosedAnnulus,X)) := j '' {x|x.1≠1}

private theorem collar_change (j : C(ClosedAnnulus,X)) (embed : IsEmbedding j)
    (op : IsOpen (outerBand j)) (f v : Circle ≃ₜ Circle)
    (agree : signedDegree (f:C(_,_))=signedDegree (v:C(_,_))) :
    ∃ H : X ≃ₜ X, (∀ z,H (j (0,v z))=j (0,f z)) ∧ ∀ x∉range j,H x=x := by
  obtain ⟨E,height,start,finish⟩:=annulus_extension f v agree
  let D:=((Homeomorph.refl I).prodCongr v.symm).trans E
  have endD (z : Circle) : D (1,z)=(1,z) := (finish (v.symm z)).trans (Prod.ext rfl (v.apply_symm_apply z))
  have startD (z : Circle) : D (0,v z)=(0,f z) := by
    change E (0,v.symm (v z))=_
    rw [Homeomorph.symm_apply_apply,start]
  have dh (p : ClosedAnnulus) : (D p).1=p.1 := height _
  let Y:=(outerBand j)ᶜ
  letI : CompactSpace Y:=isCompact_iff_compactSpace.mp op.isClosed_compl.isCompact
  let l : C(Y,X):=⟨Subtype.val,continuous_subtype_val⟩
  have cov (x : X) : x∈range l ∨ x∈range j := by
    by_cases h : x∈Y
    · exact Or.inl ⟨⟨x,h⟩,rfl⟩
    · obtain ⟨p,_,ep⟩:=Classical.not_not.mp h
      exact Or.inr ⟨p,ep⟩
  have cross (a : Y) (b : ClosedAnnulus) : l a=j b ↔ l a=j (D b) := by
    have last (u : ClosedAnnulus) (e : l a=j u) : u.1=1 := by
      by_contra n
      exact a.property ⟨u,n,e.symm⟩
    have fixed (hb : b.1=1) : D b=b := by
      rcases b with ⟨t,z⟩
      change t=1 at hb; subst t
      exact endD z
    constructor
    · intro e; rwa [fixed (last b e)]
    · intro e
      rwa [fixed ((dh b).symm.trans (last (D b) e))] at e
  let right : C(ClosedAnnulus,X) := j.comp ⟨D,D.continuous⟩
  have rangeRight : range right=range j:=D.surjective.range_comp j
  obtain ⟨H,hl,hr⟩:=paste l j l right
    Subtype.val_injective embed.injective Subtype.val_injective (embed.injective.comp D.injective)
    cov (fun x=>by rw [rangeRight]; exact cov x) cross
  refine ⟨H,fun z=>(hr (0,v z)).trans (congrArg j (startD z)),?_⟩
  intro x off
  exact hl ⟨x,fun e=>off ⟨e.choose,e.choose_spec.2⟩⟩

/-- Two disjoint parametrized compact collars, open up to their inner ends.
The outer ends have the specified circle parametrizations. -/
structure Collars (p : Bool→C(Circle,X)) where
  chart : Bool→C(ClosedAnnulus,X)
  embedded : ∀ b, IsEmbedding (chart b)
  opens : ∀ b, IsOpen (outerBand (chart b))
  disjoint : Disjoint (range (chart false)) (range (chart true))
  boundary : ∀ b z,chart b (0,z)=p b z

/-- One boundary-preserving homeomorphism reversing both signed boundary
parametrizations. Its restrictions can be arbitrary negative maps. -/
def ReversesBanks (p : Bool→C(Circle,X)) : Prop :=
    ∃ (R : X≃ₜX) (v : Bool→Circle≃ₜCircle),
      (∀ b,signedDegree (v b:C(_,_))=.ofAdd (-1)) ∧ ∀ b z,R (p b z)=p b (v b z)

private theorem id_degree : signedDegree (ContinuousMap.id Circle)=.ofAdd 1 := by
  rw [←power_degree (1:ℤ)]
  apply congrArg signedDegree
  apply ContinuousMap.ext; intro z
  change z=z^(1:ℤ); simp

/-- All same-degree boundary changes on the two prescribed banks extend.
The space can be any compact Hausdorff space carrying the two collars. -/
theorem extend_paired {p : Bool→C(Circle,X)} (c : Collars p) (rev : ReversesBanks p)
    (u : Bool→Circle≃ₜCircle) (same : signedDegree (u false:C(_,_))=signedDegree (u true:C(_,_))) :
    ∃ H : X≃ₜX,∀ b z,H (p b z)=p b (u b z) := by
  have sign (b : Bool) : signedDegree (u b:C(_,_))=signedDegree (u false:C(_,_)) := by
    cases b; rfl; exact same.symm
  obtain ⟨d,J,start,finish⟩:=canonical (u false)
  have deg:=isoDegree J
  rw [start,finish,dir_degree] at deg
  obtain ⟨R,v,degrees,onR⟩ : ∃ (R : X≃ₜX) (v : Bool→Circle≃ₜCircle),
      (∀b,signedDegree (u b:C(_,_))=signedDegree (v b:C(_,_))) ∧
      ∀b z,R (p b z)=p b (v b z) := by
    cases d
    · refine ⟨.refl X,fun _=>.refl Circle,fun b=>(sign b).trans (deg.trans id_degree.symm),fun _ _=>rfl⟩
    · obtain ⟨R,v,negative,onR⟩:=rev
      exact ⟨R,v,fun b=>(sign b).trans (deg.trans (negative b).symm),onR⟩
  choose H along off using fun b=>collar_change (c.chart b) (c.embedded b) (c.opens b) (u b) (v b) (degrees b)
  have effect (b : Bool) (z : Circle) : H b (p b (v b z))=p b (u b z) := by
    simpa only [c.boundary] using along b z
  have inrange (b : Bool) (z : Circle) : p b z ∈range (c.chart b):=⟨(0,z),c.boundary b z⟩
  refine ⟨(R.trans (H false)).trans (H true),?_⟩
  intro b z
  change H true (H false (R (p b z)))=_
  rw [onR]
  cases b
  · rw [effect,off true _ (fun h=>Set.disjoint_left.mp c.disjoint (inrange _ _) h)]
  · rw [off false _ (fun h=>Set.disjoint_left.mp c.disjoint h (inrange _ _)),effect]

def ModelCollars : Prop := ∀ r : ℕ,Nonempty (Collars (model r))
def ModelReversal : Prop := ∀ r : ℕ,ReversesBanks (model r)

theorem boundaryExtension_of_collars (c : ModelCollars) (rev : ModelReversal) : BoundaryExtension := by
  intro r u hu
  letI := Seed.PerimeterArcs.page_t2 (2*r+1)
  exact extend_paired (c r).some (rev r) u hu

end EmbeddedSurfaces.Geometry.SurfaceBanks
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.extend_paired
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.boundaryExtension_of_collars
