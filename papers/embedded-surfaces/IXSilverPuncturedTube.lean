import IXSilverCompact
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import TubeCoverHomology

/-! Meridians in an arbitrary oriented tubular chart on a classical knot.
Delete a different point of the core, then apply Mayer–Vietoris with the
tube over the punctured parameter circle as its contractible member. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube
open RimIncidence SeifertGeometry
abbrev P {n : ℕ} (q : StandardSphere n) := ↥({q}ᶜ : Set (StandardSphere n))
theorem contract {n : ℕ} (q : StandardSphere n) : ContractibleSpace (P q) := by
  let c := Rim.puncture q (ContinuousLinearEquiv.refl ℝ (Euclid n))
  let e := (Homeomorph.setCongr (Rim.puncture_source q _).symm).trans (c.toHomeomorphSourceTarget.trans (Homeomorph.setCongr (Rim.puncture_target q _)))
  exact (e.trans (Homeomorph.Set.univ _)).contractibleSpace_iff.mpr inferInstance

variable {K : ClassicalKnot} (T : ProductTube K.val) (q : StandardSphere 1)

abbrev U : Set (P (K.val q)) := Subtype.val ⁻¹' (range K.val)ᶜ

def complement : U (K:=K) q ≃ₜ OpenComplement K.val where
  toFun y := ⟨y.val.val,y.property⟩
  invFun x := ⟨⟨x.val,fun h => x.property ⟨q,h.symm⟩⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def tube : C(P q × ℂ,P (K.val q)) := by
  refine ⟨fun v => ⟨T.chart (v.1.val,v.2),?_⟩,?_⟩
  · intro h
    change T.chart _=K.val q at h
    rw [← T.zero q] at h
    exact v.1.property (congrArg Prod.fst ((T.chart.isOpenEmbedding T.full).injective h))
  · exact (T.continuous_chart.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem tube_embedding : IsOpenEmbedding (tube T q) := by
  apply (IsOpenEmbedding.of_comp_iff _ (isOpen_compl_singleton (x:=K.val q)).isOpenEmbedding_subtypeVal).mp
  exact (T.chart.isOpenEmbedding T.full).comp ((isOpen_compl_singleton (x:=q)).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)

abbrev V := range (tube T q)
abbrev W := U (K:=K) q ∩ V T q

theorem cover : U (K:=K) q ∪ V T q=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x.val∈range K.val
  · obtain ⟨s,hs⟩ := h
    have hq : s≠q := by rintro rfl; exact x.property hs.symm
    exact Or.inr ⟨(⟨s,hq⟩,0),Subtype.ext ((T.zero s).trans hs)⟩
  · exact Or.inl h

theorem tube_contract : ContractibleSpace (V T q) := by
  let := contract q
  exact (tube_embedding T q).isEmbedding.toHomeomorph.symm.contractibleSpace_iff.mpr inferInstance

abbrev Star := ↥({(0:ℂ)}ᶜ : Set ℂ)
private def strip : C(P q × Star,P (K.val q)) :=
  (tube T q).comp ⟨fun v => (v.1,v.2.val),continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

private theorem coords : range (strip T q)=W T q := by
  ext x
  constructor
  · rintro ⟨⟨s,z⟩,rfl⟩
    refine ⟨?_,⟨(s,z.val),rfl⟩⟩
    rintro ⟨t,eq⟩
    change K.val t=T.chart (s.val,z.val) at eq
    rw [← T.zero t] at eq
    exact z.property ((congrArg Prod.snd ((T.chart.isOpenEmbedding T.full).injective eq)).symm)
  · rintro ⟨hx,w,hw⟩
    have hz : w.2≠0 := by
      intro eq
      apply hx
      refine ⟨w.1.val,?_⟩
      rw [←T.zero w.1.val,←eq]
      exact congrArg Subtype.val hw
    exact ⟨(w.1,⟨w.2,hz⟩),hw⟩

def stripEquiv : (P q × Star) ≃ₜ W T q := by
  have h : IsEmbedding (strip T q) := (tube_embedding T q).isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  exact h.toHomeomorph.trans (Homeomorph.setCongr (coords T q))

abbrev Rad := Ioi (0:ℝ)
private instance : ContractibleSpace Rad := (convex_Ioi ..).contractibleSpace ⟨1,by norm_num [Rad]⟩

def polar : (Circle × (P q × Rad)) ≃ₜ W T q :=
  (Homeomorph.prodAssoc Circle (P q) Rad).symm.trans <|
    ((Homeomorph.prodComm Circle (P q)).prodCongr (Homeomorph.refl Rad)).trans <|
    (Homeomorph.prodAssoc (P q) Circle Rad).trans <|
    ((Homeomorph.refl (P q)).prodCongr (homeomorphUnitSphereProd ℂ).symm).trans (stripEquiv T q)

theorem overlap_connected : PathConnectedSpace (W T q) := by
  let := contract q
  exact (polar T q).pathConnectedSpace

private def sectionMap (p : P q) : C(Circle,Circle × (P q × Rad)) :=
  ⟨fun z => (z,p,⟨1,by norm_num [Rad]⟩), by fun_prop⟩

def circle (p : P q) : C(Circle,W T q) := (polar T q).toHomotopyEquiv.toFun.comp (sectionMap q p)

theorem circle_val (p : P q) (z : Circle) : (circle T q p z).val.val=T.chart (p.val,(z:ℂ)) := by
  change T.chart (p.val,(1:ℝ) • (z:ℂ))=_
  rw [one_smul]

theorem circle_bijective (p : P q) : Bijective (onLoops (circle T q p) 1) := by
  let := contract q
  let y : P q × Rad := (p,⟨1,by norm_num [Rad]⟩)
  let : Unique (Loops _ y) := uniqueOfSubsingleton 1
  let E := (product (1:Circle) y).trans (MulEquiv.prodUnique (N:=Loops _ y))
  have idEq (x : Loops Circle 1) : E (onLoops (sectionMap q p) 1 x)=x := by
    change onLoops (ContinuousMap.fst : C(Circle × (P q × Rad),Circle)) _ (onLoops (sectionMap q p) 1 x)=x
    rw [←onLoops_comp]
    apply toPathClass_injective
    change (toPathClass x).map (ContinuousMap.id Circle)=toPathClass x
    induction toPathClass x using Path.Homotopic.Quotient.ind with | mk w => rfl
  have b : Bijective (onLoops (sectionMap q p) 1) := by
    exact ⟨fun {a b} h => (idEq a).symm.trans ((congrArg E h).trans (idEq b)),fun z => ⟨E z,E.injective (idEq _)⟩⟩
  change Bijective (onLoops ((polar T q).toHomotopyEquiv.toFun.comp (sectionMap q p)) 1)
  have he : ⇑(onLoops ((polar T q).toHomotopyEquiv.toFun.comp (sectionMap q p)) 1) =
      (loopEquiv (polar T q).toHomotopyEquiv ((sectionMap q p) 1)) ∘ onLoops (sectionMap q p) 1 :=
    funext (fun x => onLoops_comp _ _ _ x)
  rw [he]
  exact (loopEquiv (polar T q).toHomotopyEquiv _).bijective.comp b

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.contract
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.tube_embedding
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.cover
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.tube_contract
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.stripEquiv
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.polar
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.circle_val
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.PuncturedTube.circle_bijective
