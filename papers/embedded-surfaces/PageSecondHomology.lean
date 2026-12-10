import EmbeddedSurfaces.Geometry.SeedMarkedProduct
import EmbeddedSurfaces.Geometry.SeedDiskDual
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Singular.Contractible

/-! Positive-degree homology of the actual disk-bicollar cover. A finite
disjoint union of acyclic open pieces is acyclic in positive degree. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Set Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
open OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageSecondHomology

abbrev Vanishes (n : ℕ) (X : Type) [TopologicalSpace X] :=
  IsZero ((integralHomology n).obj (TopCat.of X))

private theorem transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {n} (h : Vanishes n Y) : Vanishes n X :=
  h.of_iso ((integralHomology n).mapIso (TopCat.isoOfHomeo e))

private theorem empty (n : ℕ) (X : Type) [TopologicalSpace X] [IsEmpty X] : Vanishes n X := by
  cases n with
  | zero => exact isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of ℤ ℤ) (TopCat.of X)
  | succ n =>
    letI : Subsingleton X := ⟨fun x => isEmptyElim x⟩
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) _ _ (TopCat.of X) (Nat.succ_ne_zero n)

section Disjoint
variable {X : Type} [TopologicalSpace X] {U V : Set X} (oU : IsOpen U) (oV : IsOpen V)
    (all : U ∪ V=univ) (sep : Disjoint U V)
local notation "R" => ModuleCat.of ℤ ℤ
private abbrev merge (n : ℕ) := SSet.mayerVietorisFromBiprod R
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
  (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n
include oU oV all sep in
private theorem merge_iso (n : ℕ) : IsIso (merge (U:=U) (V:=V) n) := by
  letI : IsEmpty ↥(U ∩ V) := ⟨fun x => disjoint_left.mp sep x.property.1 x.property.2⟩
  haveI : Mono (merge (U:=U) (V:=V) n) :=
    (TopCat.mayerVietoris_exact₂ (X:=TopCat.of X) R oU oV all n).mono_g ((empty n ↥(U ∩ V)).eq_of_src _ _)
  haveI : Epi (merge (U:=U) (V:=V) n) := by
    cases n with
    | zero => exact TopCat.epi_mayerVietorisFromBiprod_zero (X:=TopCat.of X) R all
    | succ k =>
      exact (TopCat.mayerVietoris_exact₃ (X:=TopCat.of X) R oU oV all (k+1) k).epi_f
        ((empty k ↥(U ∩ V)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Additivity on a disjoint two-open cover. Its two components are the
literal inclusion maps on ordinary integral singular homology, in all degrees. -/
def disjointBiprod (n : ℕ) :
    (integralHomology n).obj (TopCat.of U) ⊞ (integralHomology n).obj (TopCat.of V) ≅
      (integralHomology n).obj (TopCat.of X) := by
  letI := merge_iso oU oV all sep n
  exact asIso (merge (U:=U) (V:=V) n)

theorem disjointBiprod_inl (n : ℕ) :
    biprod.inl ≫ (disjointBiprod oU oV all sep n).hom =
      (integralHomology n).map (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
  SSet.inl_mayerVietorisFromBiprod .. 
theorem disjointBiprod_inr (n : ℕ) :
    biprod.inr ≫ (disjointBiprod oU oV all sep n).hom =
      (integralHomology n).map (TopCat.ofHom (ContinuousMap.subtypeVal V)) :=
  SSet.inr_mayerVietorisFromBiprod ..
end Disjoint

private theorem contract {X : Type} [TopologicalSpace X] [ContractibleSpace X] (k : ℕ) :
    Vanishes (k+1) X := isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of X) (Nat.succ_ne_zero _)

private theorem gluing {X : Type} [TopologicalSpace X] {U V : Set X} (oU : IsOpen U)
    (oV : IsOpen V) (all : U ∪ V=univ) (k : ℕ) (hU : Vanishes (k+1) U)
    (hV : Vanishes (k+1) V) (hE : Vanishes k ↥(U ∩ V)) : Vanishes (k+1) X := by
  have E := TopCat.mayerVietoris_exact₃ (X:=TopCat.of X) (ModuleCat.of ℤ ℤ) oU oV all (k+1) k
  exact E.isZero_of_both_isZero ((biprod_isZero_iff _ _).mpr ⟨hU,hV⟩) hE

private def part {X : Type} [TopologicalSpace X] {A Z : Set X} (h : A ⊆ Z) :
    ↥((Subtype.val : Z → X) ⁻¹' A) ≃ₜ A where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,h p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem disjointPair {X : Type} [TopologicalSpace X] {A B : Set X}
    (oA : IsOpen A) (oB : IsOpen B) (h : Disjoint A B) (k : ℕ)
    (hA : Vanishes (k+1) A) (hB : Vanishes (k+1) B) : Vanishes (k+1) ↥(A ∪ B) := by
  let U := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A
  let V := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B
  letI : IsEmpty ↥(U ∩ V) := ⟨fun p => disjoint_left.mp h p.property.1 p.property.2⟩
  apply gluing (oA.preimage continuous_subtype_val) (oB.preimage continuous_subtype_val) _ k
    (transport (part (Z:=A ∪ B) subset_union_left) hA) (transport (part (Z:=A ∪ B) subset_union_right) hB)
    (empty _ ↥(U ∩ V))
  exact eq_univ_iff_forall.mpr fun p => p.property

private theorem disjointUnion {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : ι → Set X)
    (op : ∀ i, IsOpen (U i)) (disj : Pairwise fun i j => Disjoint (U i) (U j))
    (k : ℕ) (vanishes : ∀ i, Vanishes (k+1) (U i)) : Vanishes (k+1) ↥(⋃ i, U i) := by
  classical
  have aux (s : Finset ι) : Vanishes (k+1) ↥(⋃ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : (⋃ i ∈ (∅ : Finset ι),U i)=∅ := by simp
      rw [e]; exact empty _ _
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      apply disjointPair (op i) (isOpen_biUnion fun j _ => op j) _ k (vanishes i) ih
      exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        disj (fun h => hi (h ▸ hj))
  have e : (⋃ i ∈ (Finset.univ : Finset ι),U i)=⋃ i, U i := by simp
  exact e ▸ aux Finset.univ

private theorem intersection_union {X ι κ : Type} [TopologicalSpace X] (P : StarCover ι κ X) :
    P.U ∩ (⋃ i, P.V i)=⋃ j : ι × κ, P.E j.1 j.2 := by
  ext p; constructor
  · rintro ⟨hu,hv⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    obtain ⟨j,hj⟩ := P.common hu hi
    exact mem_iUnion.mpr ⟨(i,j),hj⟩
  · intro h
    obtain ⟨⟨i,j⟩,he⟩ := mem_iUnion.mp h
    exact ⟨P.overlap_subset_left i j he,mem_iUnion.mpr ⟨i,P.overlap_subset_right i j he⟩⟩

private theorem pairwise_edges {X ι κ : Type} [TopologicalSpace X] (P : StarCover ι κ X) :
    Pairwise fun i j : ι × κ => Disjoint (P.E i.1 i.2) (P.E j.1 j.2) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  by_cases e : i=a
  · subst a
    exact P.disjoint_overlaps i (fun e => h (Prod.ext rfl e))
  · exact (P.disjoint_sides e).mono (P.overlap_subset_right i j) (P.overlap_subset_right a b)

private theorem star {X ι κ : Type} [TopologicalSpace X] [Fintype ι] [Fintype κ]
    (P : StarCover ι κ X) (k : ℕ) (hu : Vanishes (k+2) P.U)
    (hv : ∀ i, Vanishes (k+2) (P.V i)) (he : ∀ i j, Vanishes (k+1) (P.E i j)) : Vanishes (k+2) X := by
  have all : P.U ∪ (⋃ i, P.V i)=univ := eq_univ_iff_forall.mpr fun p => (P.cover p).imp_right fun h => mem_iUnion.mpr h
  let edges : ι × κ → Set X := fun j => P.E j.1 j.2
  have A := disjointUnion P.V P.openV P.disjoint_sides (k+1) hv
  have B : Vanishes (k+1) ↥(⋃ i, edges i) :=
    disjointUnion edges (fun j => P.openE j.1 j.2) (pairwise_edges P) k (fun j => he j.1 j.2)
  have C : Vanishes (k+1) ↥(P.U ∩ ⋃ i, P.V i) :=
    transport (Homeomorph.setCongr (intersection_union P)) B
  exact gluing (U:=P.U) (V:=⋃ i, P.V i) P.openU (isOpen_iUnion P.openV) all (k+1) hu A C

/-- The solid cut along the disk system is contractible; disjoint open
bicollars and both overlap halves are contractible. Consequently the
uncut solid has no integral singular homology in degree two or higher. -/
theorem solid_isZero (g k : ℕ) : Vanishes (k+2) (body g) := by
  let p : DiskDual.cutSet g := Classical.choice inferInstance
  exact star (DiskDual.cover g p) k (contract (X:=DiskDual.cutSet g) _)
    (fun i => contract (X:=DiskBicollar.side i) _) (fun i j => contract (X:=DiskDual.overlap i j) _)

theorem page_higher_isZero (g k : ℕ) : Vanishes (k+2) (ProductMarking.Page g) := by
  let E := ProductMarking.actual g
  let f : C(ProductMarking.Page g,body g) := (E.symm : C(_,_)).comp ((ContinuousMap.id _).prodMk (.const _ (0:unitInterval)))
  let h : C(body g,ProductMarking.Page g) := (ContinuousMap.fst : C(ProductMarking.Page g × unitInterval,ProductMarking.Page g)).comp (E : C(_,_))
  let A := TopCat.ofHom f
  let B := TopCat.ofHom h
  let F := integralHomology (k+2)
  have e : A ≫ B=𝟙 _ := TopCat.ext (fun x => congrArg Prod.fst (E.apply_symm_apply (x,0)))
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 (F.obj _)=0
  rw [← F.map_id,←e,F.map_comp,(solid_isZero g k).eq_of_tgt (F.map A) 0,zero_comp]

theorem page_isZero (g : ℕ) : Vanishes 2 (ProductMarking.Page g) := page_higher_isZero g 0

end EmbeddedSurfaces.Geometry.Seed.PageSecondHomology
#print axioms EmbeddedSurfaces.Geometry.Seed.PageSecondHomology.solid_isZero
#print axioms EmbeddedSurfaces.Geometry.Seed.PageSecondHomology.page_isZero

#print axioms EmbeddedSurfaces.Geometry.Seed.PageSecondHomology.disjointBiprod
