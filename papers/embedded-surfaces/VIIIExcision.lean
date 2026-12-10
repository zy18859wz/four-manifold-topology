import OrderedChartReflection
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-! Excision for the actual relative singular homology functor used by
the chart-orientation tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits Function Topology Set
namespace EmbeddedSurfaces.Geometry.LocalOrientation
open ChartLocalization

/-- Relative chains of a pushout square of monomorphisms are isomorphic. -/
theorem pushout_chains {P Q : SSetPair.{0}} (f : P ⟶ Q)
    (sq : IsPushout P.hom f.left f.right Q.hom) :
    IsIso (SSetPair.chainComplexMap f R) := by
  let t := SSet.chainComplexMap P.hom R
  let l := SSet.chainComplexMap f.left R
  let r := SSet.chainComplexMap f.right R
  let b := SSet.chainComplexMap Q.hom R
  let u := P.chainComplexπ R
  let v := Q.chainComplexπ R
  let a := SSetPair.chainComplexMap f R
  have H : IsPushout t l r b := sq.map ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj R)
  have tu : t ≫ u=0 := P.chainComplex_condition R
  have bv : b ≫ v=0 := Q.chainComplex_condition R
  have rv : r ≫ v = u ≫ a := SSetPair.chainComplexπ_naturality R f
  let k := H.desc u 0 (by rw [tu,comp_zero])
  have rk : r ≫ k=u := H.inl_desc ..
  have bk : b ≫ k=0 := H.inr_desc ..
  obtain ⟨w,hw⟩ := CokernelCofork.IsColimit.desc' (Q.isColimitCokernelCoforkChainComplex R) k bk
  change v ≫ w=k at hw
  refine ⟨w,?_,?_⟩
  · apply (cancel_epi u).mp
    change u ≫ a ≫ w = u ≫ 𝟙 _
    rw [←Category.assoc,←rv,Category.assoc,hw,rk,Category.comp_id]
  · apply (cancel_epi v).mp
    change v ≫ w ≫ a=v ≫ 𝟙 _
    rw [←Category.assoc,hw,Category.comp_id]
    apply H.hom_ext
    · rw [←Category.assoc,rk,rv]
    · rw [←Category.assoc,bk,zero_comp,bv]

variable {X : TopCat.{0}} (U V : Set X)

private abbrev small := X.smallSingularSubcomplex ![U,V]
private abbrev inU := X.toSmallSingularSubcomplex ![U,V] (Matrix.cons_val_zero U ![V]).superset
private abbrev inV := X.toSmallSingularSubcomplex ![U,V]
  ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset

private instance : Mono (inV U V) :=
  mono_of_mono_fac (TopCat.toSmallSingularSubcomplex_ι _ _)

private abbrev smallPair := SSetPair.of (inV U V)
private abbrev interPair :=
  SSetPair.of (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V)))))
private abbrev bigPair := TopPair.toSSetPair.obj (TopPair.ofSubset (X:=X) V)

private def fromInter : interPair U V ⟶ smallPair U V :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V)))))
    (inU U V) (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).w.symm

private def toBig : smallPair U V ⟶ bigPair V :=
  SSetPair.homMk (𝟙 _) (small U V).ι (by
    rw [Category.id_comp]
    exact (TopCat.toSmallSingularSubcomplex_ι ![U,V] ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset).symm)

private theorem fromInter_iso : IsIso (SSetPair.chainComplexMap (fromInter U V) R) :=
  pushout_chains _ (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V)

private theorem toBig_iso (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ) (n : ℕ) :
    IsIso (SSetPair.homologyMap (toBig U V) R n) := by
  have : QuasiIso (SSet.chainComplexMap (toBig U V).left R) := by
    change QuasiIso (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj R).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have : QuasiIso (SSet.chainComplexMap (toBig U V).right R) := by
    apply TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι
    · intro i; fin_cases i <;> assumption
    · apply Set.eq_univ_of_forall
      intro x
      have hx : x∈U ∪ V := hc ▸ Set.mem_univ x
      rcases hx with h|h
      · exact mem_iUnion.mpr ⟨0,h⟩
      · exact mem_iUnion.mpr ⟨1,h⟩
  exact SSetPair.isIso_homologyMap_of_quasiIso _ _ n


/-- The canonical map of punctured pairs induced by an embedding. -/
def punctureMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : Injective i) (p : Y) : puncture p ⟶ puncture (i p) :=
  TopPair.ofSubsetMap (TopCat.ofHom i) (fun _ hx he => hx (hi he))

private def leftChart {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsEmbedding i) (p : Y) :
    (puncture p).snd ≃ₜ ↥(range i ∩ {z | z ≠ i p}) := by
  let j : (puncture p).snd → ↥(range i ∩ {z | z ≠ i p}) :=
    fun x => ⟨i x.val,⟨x.val,rfl⟩,fun e => x.property (hi.injective e)⟩
  have e : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp (hi.comp IsEmbedding.subtypeVal)
  apply e.toHomeomorphOfSurjective
  rintro ⟨_,⟨x,rfl⟩,hx⟩
  exact ⟨⟨x,fun h => hx (congrArg i h)⟩,rfl⟩

private def chartPair {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsEmbedding i) (p : Y) :
    TopPair.toSSetPair.obj (puncture p) ⟶ interPair (X:=TopCat.of Z) (range i) {z | z ≠ i p} :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.isoOfHomeo (X:= (puncture p).snd)
      (Y:= TopCat.of ↥(range i ∩ {z | z ≠ i p})) (leftChart i hi p)).hom)
    (TopCat.toSSet.map (TopCat.isoOfHomeo (X:=TopCat.of Y) (Y:=TopCat.of (range i)) hi.toHomeomorph).hom)
    (by change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
        rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]; rfl)

private theorem chartPair_iso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsEmbedding i) (p : Y) (n : ℕ) :
    IsIso (SSetPair.homologyMap (chartPair i hi p) R n) := by
  have : IsIso (chartPair i hi p).left := by
    exact CategoryTheory.Functor.map_isIso TopCat.toSSet (TopCat.isoOfHomeo (X:=(puncture p).snd)
      (Y:=TopCat.of ↥(range i ∩ {z | z ≠ i p})) (leftChart i hi p)).hom
  have : IsIso (chartPair i hi p).right := by
    exact CategoryTheory.Functor.map_isIso TopCat.toSSet (TopCat.isoOfHomeo (X:=TopCat.of Y)
      (Y:=TopCat.of (range i)) hi.toHomeomorph).hom
  exact SSetPair.isIso_homologyMap_of_quasiIso _ _ n

/-- Excision at a point for an arbitrary open embedding. -/
theorem punctureMap_iso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z]
    (i : C(Y,Z)) (hi : IsOpenEmbedding i) (p : Y) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (punctureMap i hi.injective p) R n) := by
  let U := range i
  let V := {z | z ≠ i p}
  have u : IsOpen U := hi.isOpen_range
  have v : IsOpen V := isOpen_compl_singleton
  have whole : U ∪ V=univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases h : z=i p
    · exact Or.inl ⟨p,h.symm⟩
    · exact Or.inr h
  have fac : TopPair.toSSetPair.map (punctureMap i hi.injective p) =
      chartPair i hi.isEmbedding p ≫ fromInter (X:=TopCat.of Z) U V ≫ toBig (X:=TopCat.of Z) U V := by
    ext : 2 <;> rfl
  change IsIso (SSetPair.homologyMap (TopPair.toSSetPair.map _) R n)
  rw [fac,SSetPair.homologyMap_comp,SSetPair.homologyMap_comp]
  have := chartPair_iso i hi.isEmbedding p n
  have := toBig_iso (X:=TopCat.of Z) U V u v whole n
  have := fromInter_iso (X:=TopCat.of Z) U V
  have : IsIso (SSetPair.homologyMap (fromInter (X:=TopCat.of Z) U V) R n) := by
    change IsIso (HomologicalComplex.homologyMap _ _)
    infer_instance
  infer_instance

end EmbeddedSurfaces.Geometry.LocalOrientation
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.punctureMap_iso
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.pushout_chains
