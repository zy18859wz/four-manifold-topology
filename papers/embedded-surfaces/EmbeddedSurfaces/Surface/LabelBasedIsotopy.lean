import EmbeddedSurfaces.Surface.LabelRecovery
import EmbeddedSurfaces.Geometry.RimDiskRoofStep

/-! Free changes of the orientation, parametrization and access of an
embedded circle give signed conjugacy in the actual surface group. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Labels
open RimIncidence
private theorem generator_sign (e : Zc ≃* Zc) :
    e (.ofAdd 1)=.ofAdd 1 ∨ e (.ofAdd 1)=(.ofAdd 1 : Zc)⁻¹ := by
  obtain ⟨w,hw⟩:=e.surjective (.ofAdd 1)
  have h:=MonoidHom.apply_mint Zc e.toMonoidHom w
  change e w=(e (.ofAdd 1))^w.toAdd at h
  rw [hw] at h
  have eqn:=congrArg Multiplicative.toAdd h
  change 1=w.toAdd*(e (.ofAdd 1)).toAdd at eqn
  have un : IsUnit (e (.ofAdd 1)).toAdd := isUnit_iff_dvd_one.mpr ⟨w.toAdd,eqn.trans (mul_comm ..)⟩
  rcases Int.isUnit_eq_one_or un with s|s
  · exact Or.inl (congrArg Multiplicative.ofAdd s)
  · exact Or.inr (congrArg Multiplicative.ofAdd s)

private theorem circle_sign (e : Circle ≃ₜ Circle) (k : Arrow (1:Circle) (e 1)) :
    let w := (winding 1).symm (.ofAdd 1)
    Based.equivalence e k w=w ∨ Based.equivalence e k w=w⁻¹ := by
  let a:=Based.equivalence e k
  obtain pos|neg:=generator_sign (((winding 1).symm.trans a).trans (winding 1))
  · exact Or.inl ((winding 1).eq_symm_apply.mpr pos)
  · right; apply (winding 1).injective
    rw [map_inv,MulEquiv.apply_symm_apply]; exact neg

private theorem changed_lead {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x : X} {q : Y} (a b : Arrow q (f x)) (w : Loops X x) :
    IsConj (mapBasedLoops f a w) (mapBasedLoops f b w) := by
  apply isConj_iff.mpr
  refine ⟨toLoop (b ▷ a.symm),?_⟩
  apply toPathClass_injective
  simp [toPathClass_mapBasedLoops,Path.Homotopic.Quotient.trans_assoc]

variable {S : ClosedOriented 2} {q : S.carrier}

private theorem homotopy_param (a b : ParamCurve S) (same : a.cls=b.cls) :
    ∃ e : Circle≃ₜCircle, Nonempty (a.curve.Homotopy (b.curve.comp (e : C(Circle,Circle)))) := by
  obtain ⟨I,h0,h1⟩:=(curveClass_eq_iff _ _ _).mp same
  let m:=((I.atTime 1).val : C(S.carrier,S.carrier)).comp a.curve
  have eqn : range m=range b.curve := by
    rw [show range m=(I.atTime 1).val '' range a.curve from range_comp (I.atTime 1).val a.curve]
    exact congrArg Subtype.val h1
  have em : IsEmbedding m := (I.atTime 1).val.isEmbedding.comp a.embedded
  let e:=(em.toHomeomorph.trans (Homeomorph.setCongr eqn)).trans b.embedded.toHomeomorph.symm
  have post : b.curve.comp (e : C(Circle,Circle))=m := by
    apply ContinuousMap.ext; intro z
    let x : range b.curve := ⟨m z,eqn ▸ mem_range_self z⟩
    exact congrArg Subtype.val (b.embedded.toHomeomorph.apply_symm_apply x)
  refine ⟨e,post ▸ ⟨?_⟩⟩
  exact { toFun := fun s => (I.atTime s.1).val (a.curve s.2)
          continuous_toFun := I.forward.comp (continuous_fst.prodMk (a.curve.continuous.comp continuous_snd))
          map_zero_left := fun _=>by rw [h0]; rfl
          map_one_left := fun _=>rfl }

/-- Equality of actual unoriented isotopy classes implies signed conjugacy
with both connectors arbitrary. This direction needs no curve-isotopy theorem. -/
theorem BasedCurve.signed_of_same_class (a b : BasedCurve S q) (same : a.cls=b.cls) :
    IsConj a.element b.element ∨ IsConj a.element⁻¹ b.element := by
  obtain ⟨e,⟨H⟩⟩:=homotopy_param a.toParamCurve b.toParamCurve same
  let w:=(winding 1).symm (.ofAdd 1)
  let k : Arrow (1:Circle) (e 1):=.mk (PathConnectedSpace.somePath _ _)
  let lead:=b.connector ▷ k.map b.curve
  have transported := (Based.homotopy H 1 lead w).trans (Based.compose (e : C(Circle,Circle)) b.curve k b.connector w).symm
  have change := changed_lead a.curve a.connector (lead ▷ (Path.Homotopic.Quotient.mk (H.evalAt 1)).symm) w
  rw [transported] at change
  have mapped : mapBasedLoops (e : C(Circle,Circle)) k w=Based.equivalence e k w:=rfl
  rw [mapped] at change
  obtain pos|neg:=circle_sign e k
  · rw [pos] at change
    exact Or.inl change
  · rw [neg,map_inv] at change
    right
    obtain ⟨v,hv⟩:=isConj_iff.mp change
    apply isConj_iff.mpr
    refine ⟨v,?_⟩
    change MulAut.conj v (a.element⁻¹)=b.element
    have he : MulAut.conj v a.element=b.element⁻¹:=hv
    rw [map_inv,he,inv_inv]
end EmbeddedSurfaces.Geometry.Labels
#print axioms EmbeddedSurfaces.Geometry.Labels.BasedCurve.signed_of_same_class
