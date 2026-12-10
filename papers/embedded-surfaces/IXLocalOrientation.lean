import Batteries.Tactic.OpenPrivate
import VIIIManifoldOrientation
import VIIIExcision

/-! Orientability of open submanifolds in the local singular homology definition. -/
noncomputable section
open CategoryTheory Function Set Topology
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.CoherentOrientation
open ChartLocalization LocalOrientation
open private interPair fromInter toBig fromInter_iso toBig_iso from VIIIExcision
abbrev pair {Y : Type} [TopologicalSpace Y] (K : Set Y) :=
  TopPair.ofSubset (X:=TopCat.of Y) Kᶜ

def supportMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (C : Set Z) : pair (i ⁻¹' C) ⟶ pair C :=
  TopPair.ofSubsetMap (TopCat.ofHom i) (fun _ hx => hx)

private def supportChart {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsEmbedding i) (C : Set Z) :
    (pair (i ⁻¹' C)).snd ≃ₜ ↥(range i ∩ Cᶜ) := by
  let j : (pair (i ⁻¹' C)).snd → ↥(range i ∩ Cᶜ) :=
    fun x => ⟨i x.val,⟨x.val,rfl⟩,x.property⟩
  have e : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp (hi.comp IsEmbedding.subtypeVal)
  apply e.toHomeomorphOfSurjective
  rintro ⟨_,⟨x,rfl⟩,hx⟩
  exact ⟨⟨x,hx⟩,rfl⟩

private def pairIso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsEmbedding i) (C : Set Z) :
    TopPair.toSSetPair.obj (pair (i ⁻¹' C)) ⟶ interPair (X:=TopCat.of Z) (range i) Cᶜ :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.isoOfHomeo (X:= (pair (i ⁻¹' C)).snd)
      (Y:= TopCat.of ↥(range i ∩ Cᶜ)) (supportChart i hi C)).hom)
    (TopCat.toSSet.map (TopCat.isoOfHomeo (X:=TopCat.of Y) (Y:=TopCat.of (range i)) hi.toHomeomorph).hom)
    (by change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
        rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]; rfl)

private theorem pairIso_iso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsEmbedding i) (C : Set Z) (n : ℕ) :
    IsIso (SSetPair.homologyMap (pairIso i hi C) R n) := by
  have : IsIso (pairIso i hi C).left := by
    exact CategoryTheory.Functor.map_isIso TopCat.toSSet (TopCat.isoOfHomeo (X:=(pair (i ⁻¹' C)).snd)
      (Y:=TopCat.of ↥(range i ∩ Cᶜ)) (supportChart i hi C)).hom
  have : IsIso (pairIso i hi C).right := by
    exact CategoryTheory.Functor.map_isIso TopCat.toSSet (TopCat.isoOfHomeo (X:=TopCat.of Y)
      (Y:=TopCat.of (range i)) hi.toHomeomorph).hom
  exact SSetPair.isIso_homologyMap_of_quasiIso _ _ n


theorem supportMap_iso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y,Z)) (hi : IsOpenEmbedding i) (C : Set Z) (hc : IsClosed C) (inside : C ⊆ range i)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap (supportMap i C) R n) := by
  let U := range i
  let V := Cᶜ
  have whole : U ∪ V = univ := eq_univ_of_forall (fun z => by
    by_cases h : z∈C
    · exact Or.inl (inside h)
    · exact Or.inr h)
  have fac : TopPair.toSSetPair.map (supportMap i C) =
      pairIso i hi.isEmbedding C ≫ fromInter (X:=TopCat.of Z) U V ≫ toBig (X:=TopCat.of Z) U V := by
    ext : 2 <;> rfl
  change IsIso (SSetPair.homologyMap (TopPair.toSSetPair.map _) R n)
  rw [fac,SSetPair.homologyMap_comp,SSetPair.homologyMap_comp]
  have := pairIso_iso i hi.isEmbedding C n
  have := toBig_iso (X:=TopCat.of Z) U V hi.isOpen_range hc.isOpen_compl whole n
  have := fromInter_iso (X:=TopCat.of Z) U V
  have : IsIso (SSetPair.homologyMap (fromInter (X:=TopCat.of Z) U V) R n) := by
    change IsIso (HomologicalComplex.homologyMap _ _)
    infer_instance
  infer_instance

def atPoint {Y : Type} [TopologicalSpace Y] (K : Set Y) (x : Y) (hx : x∈K) : pair K ⟶ puncture x :=
  TopPair.ofSubsetMap (𝟙 _) (fun p h eqn => h ((show p=x from eqn).symm ▸ hx))

/-- A generator of the local homology at each point, locally given by one relative class. -/
def Orientable (n : ℕ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ o : ∀ x : Y, ℤ ≃ₗ[ℤ] localH x n,
    ∀ x : Y, ∃ (K : Set Y), x∈interior K ∧ ∃ v : ↑((pair K).singularHomology (C:=ModuleCat ℤ) R n),
      ∀ (y : Y) (hy : y∈K), TopPair.singularHomologyMap (atPoint K y hy) R n v=o y 1

theorem of_open {n : ℕ} {Y : Type} [TopologicalSpace Y] (S : ClosedOriented (n+1))
    (localizes : Rim.History.ProductChartTurn.GlobalLocal (n+1) S.carrier)
    (i : C(Y,S.carrier)) (hi : IsOpenEmbedding i) : Orientable (n+1) Y := by
  let dim := n+1
  let m (x : Y) := TopPair.singularHomologyMap (punctureMap i hi.injective x) R dim
  have iso (x : Y) : IsIso (m x) := punctureMap_iso i hi x dim
  let l (x : Y) := (asIso (m x)).toLinearEquiv
  let o (x : Y) := (S.orientation.trans (LinearEquiv.ofBijective
    ((puncture (i x)).singularHomologyπ R dim).hom (localizes (i x)))).trans (l x).symm
  refine ⟨o,?_⟩
  intro x
  obtain ⟨C,nh,closed,inside⟩ := exists_mem_nhds_isClosed_subset (hi.isOpen_range.mem_nhds (mem_range_self x))
  let K := i ⁻¹' C
  let u := TopPair.singularHomologyMap (supportMap i C) R dim
  have isoU : IsIso u := supportMap_iso i hi C closed inside dim
  have sur := (asIso u).toLinearEquiv.surjective
  obtain ⟨v,hv⟩ := sur ((pair C).singularHomologyπ R dim (S.orientation 1))
  refine ⟨K,mem_interior_iff_mem_nhds.mpr (i.continuous.continuousAt.preimage_mem_nhds nh),v,?_⟩
  intro y hy
  have square : atPoint K y hy ≫ punctureMap i hi.injective y = supportMap i C ≫ atPoint C (i y) hy := rfl
  have eqn := congrArg (fun f => TopPair.singularHomologyMap f R dim) square
  simp only [TopPair.singularHomologyMap_comp] at eqn
  apply (l y).injective
  change ((TopPair.singularHomologyMap (atPoint K y hy) R dim ≫ m y) v)=l y (o y 1)
  rw [show TopPair.singularHomologyMap (atPoint K y hy) R dim ≫ m y = u ≫ TopPair.singularHomologyMap (atPoint C (i y) hy) R dim from eqn]
  change u v = _ at hv
  rw [ModuleCat.comp_apply,hv]
  change _ = l y ((l y).symm _)
  rw [LinearEquiv.apply_symm_apply]
  have nat := TopPair.singularHomologyπ_naturality (atPoint C (i y) hy) R dim
  have idMap : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst (atPoint C (i y) hy))) R dim = 𝟙 _ := by
    change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of S.carrier))) R dim = 𝟙 _
    rw [TopCat.toSSet.map_id,SSet.homologyMap_id]
  rw [idMap,Category.id_comp] at nat
  exact congrArg (fun f => f (S.orientation 1)) nat.symm

end EmbeddedSurfaces.Geometry.PhaseIX.CoherentOrientation
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.CoherentOrientation.supportMap_iso
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.CoherentOrientation.of_open
