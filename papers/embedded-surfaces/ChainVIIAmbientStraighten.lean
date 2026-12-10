import ChainVIIPolynomialPolygon
import ChainVIIPinchedCollar
import EmbeddedSurfaces.Surface.FillAnnularChain
import EmbeddedSurfaces.Surface.FillMarkedGraph

/-! Straighten a literal chain-preserving homeomorphism by an ambient isotopy,
relative to the other circles when altering each member. -/
noncomputable section
open Set Function Topology
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.AmbientStraighten
open Labels Labels.MarkedCircle Labels.PinchedCollar

variable {g : ℕ}

private theorem chart (i : (Fin (2*g))) : ∃ j : C₁×ℝ → (surface g),
    IsOpenEmbedding j ∧ ∀ z, j (z,0)=Graph.edge i z := by
  obtain ⟨B,full,_,_,rangeB⟩ := smooth_annulus i univ isOpen_univ (subset_univ _)
  let e : Circle×ℝ → (surface g) := B.symm
  have he : IsOpenEmbedding e := B.symm.toOpenPartialHomeomorph.isOpenEmbedding full
  let core : Circle → (surface g) := fun z => e (z,0)
  have ec : IsEmbedding core := he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let orig := ((Graph.marking g).embedded i).toHomeomorph
  let reparam : C₁ ≃ₜ Circle := (orig.trans (Homeomorph.setCongr ((Graph.edge_range i).trans rangeB.symm))).trans ec.toHomeomorph.symm
  refine ⟨e ∘ (reparam.prodCongr (Homeomorph.refl ℝ)),he.comp (reparam.prodCongr _).isOpenEmbedding,?_⟩
  intro z
  exact congrArg Subtype.val (ec.toHomeomorph.apply_symm_apply _)

variable (f : (surface g) ≃ₜ (surface g)) (keep : ∀ i : (Fin (2*g)), f '' range (Graph.edge i)=range (Graph.edge i))
include keep in
private theorem circleAction (i : (Fin (2*g))) :
    ∃ a : C₁ ≃ₜ C₁, (∀ z, Graph.edge i (a z)=f (Graph.edge i z)) ∧
    a 0=0 ∧ ∀ j : (Fin (2*g)), j≠i → ∀ z v, Graph.edge i z=Graph.edge j v → a z=z := by
  have iff' (i : (Fin (2*g))) (x : (surface g)) : x∈range (Graph.edge i) ↔ f x∈range (Graph.edge i) := by
    conv_rhs => rw [←keep i,f.injective.mem_set_image]
  let e (i : (Fin (2*g))) := ((Graph.marking g).embedded i).toHomeomorph
  let a (i : (Fin (2*g))) := ((e i).trans (f.subtype (iff' i))).trans (e i).symm
  have ev (i z) : Graph.edge i (a i z)=f (Graph.edge i z) :=
    congrArg Subtype.val ((e i).apply_symm_apply _)
  have fix (j : (Fin (2*g))) (diff : j≠i) (z v) (hit : Graph.edge i z=Graph.edge j v) : a i z=z := by
    apply ((Graph.marking g).embedded i).injective
    exact (Graph.marking g).unique diff.symm (by rw [ev,hit,←ev j]) hit
  obtain ⟨j,d,v,eqn⟩ := (Graph.marking g).based i
  exact ⟨a i,ev i,fix j d 0 v eqn,fix⟩

include keep in
private theorem oneCurve (i : (Fin (2*g))) :
    ∃ (b : Bool) (H : AllFamily (surface g)), (H.atTime 0).val=1 ∧
      (∀ z, (H.atTime 1).val (f (Graph.edge i z))=Graph.edge i (direction b z)) ∧
      (∀ j : (Fin (2*g)), j≠i → ∀ t z, (H.atTime t).val (Graph.edge j z)=Graph.edge j z) := by
  obtain ⟨a,ev,zero,fix⟩ := circleAction f keep i
  obtain ⟨b,A,start,finish,base,halfEq⟩ := MarkedCircle.straighten a zero
  let C := A.mul (Family.constant (H := (⊤ : Subgroup (C₁ ≃ₜ C₁))) ⟨a.symm,Subgroup.mem_top _⟩)
  have eval (t z) : (C.atTime t).val z=(A.atTime t).val (a.symm z) := rfl
  have id0 : (C.atTime 0).val=1 := by ext z; rw [eval,start,a.apply_symm_apply]; rfl
  let K := ⋃ j : {j : (Fin (2*g)) // j≠i}, range (Graph.edge j.val)
  have closed : IsClosed K := isClosed_iUnion_of_finite fun j => (isCompact_range (Graph.edge j.val).continuous).isClosed
  obtain ⟨e,openE,core⟩ := chart i
  obtain ⟨H,h0,applyCore,off⟩ := extend_relative e openE K closed C id0 (fun t z hz => by
    rw [core] at hz
    obtain ⟨j,v,hit⟩ := mem_iUnion.mp hz
    have fz := fix j.val j.property z v hit.symm
    rw [eval,a.symm_apply_eq.mpr fz.symm]
    rcases (Graph.marking g).anchors j.property.symm hit.symm with rfl|rfl
    · apply base
    · exact halfEq fz t)
  refine ⟨b,H,h0,?_,fun j ne t z => off t _ (mem_iUnion_of_mem ⟨j,ne⟩ (mem_range_self _))⟩
  intro z
  rw [←ev,←core,applyCore,core,eval,a.symm_apply_apply,finish]

private def product (B : (Fin (2*g)) → AllFamily (surface g)) (l : List (Fin (2*g))) : AllFamily (surface g) :=
  match l with
  | [] => Family.constant 1
  | i::r => (B i).mul (product B r)

include keep in
/-- The isotopy is performed on the actual surface. Its final representative
acts on every named circle by one of two fixed parametrizations. -/
theorem ambient :
    ∃ (b : (Fin (2*g)) → Bool) (H : AllFamily (surface g)), (H.atTime 0).val=1 ∧
      ∀ i z, (H.atTime 1).val (f (Graph.edge i z))=Graph.edge i (direction (b i) z) := by
  classical
  choose b B h0 h1 off using oneCurve f keep
  have start (l : List (Fin (2*g))) : ((product B l).atTime 0).val=1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (B i |>.atTime 0).val * ((product B l).atTime 0).val=1
      rw [h0,ih,mul_one]
  have keepAt (i z) : f (Graph.edge i z) ∈ range (Graph.edge i) := by
    rw [← keep i]; exact mem_image_of_mem _ (mem_range_self _)
  have ev (l : List (Fin (2*g))) (hn : l.Nodup) (i z) : ((product B l).atTime 1).val (f (Graph.edge i z)) =
      if i∈l then Graph.edge i (direction (b i) z) else f (Graph.edge i z) := by
    induction l with
    | nil => simp [product,Family.constant]
    | cons j l ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hn
      change (B j |>.atTime 1).val (((product B l).atTime 1).val (f (Graph.edge i z)))=_
      rw [ih nd]
      by_cases e : i=j
      · subst j
        simp only [ite_eq_right fresh,List.mem_cons_self,ite_true,h1]
      · by_cases h : i∈l
        · simp only [ite_eq_left h,List.mem_cons,e,false_or,h,ite_true,off j i e]
        · obtain ⟨v,hv⟩:=keepAt i z
          simp only [ite_eq_right h,List.mem_cons,e,false_or,h,ite_false,←hv,off j i e]
  let l := (Finset.univ : Finset (Fin (2*g))).toList
  exact ⟨b,product B l,start l,fun i z => by simpa [l] using ev l (Finset.nodup_toList _) i z⟩

#print axioms ambient
end EmbeddedSurfaces.Geometry.Seed.FillChain.AmbientStraighten
