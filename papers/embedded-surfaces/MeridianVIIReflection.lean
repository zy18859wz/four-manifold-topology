import MeridianVIIArcs
import PageSecondHomology
import TauCeti.Algebra.Category.ModuleCat.Biproducts

/-! Fiber reflection negates every integral three-class in the kernel of
projection in a circle product, provided the base map preserves degree two
homology. No dimension or homology hypothesis on the rest of the base is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Topology ContinuousMap CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
namespace EmbeddedSurfaces.Geometry.MeridianBoundary.Sign
open Arcs
local notation "R" => ModuleCat.of ℤ ℤ
abbrev push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X,Y)) :=
  (integralHomology n).map (TopCat.ofHom f)
theorem comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (n : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (x : Homology n X) :
    push n (g.comp f) x=push n g (push n f x) :=
  ConcreteCategory.congr_hom ((integralHomology n).map_comp (TopCat.ofHom f) (TopCat.ofHom g)) x
theorem htpy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) {f g : C(X,Y)}
    (H : f.Homotopy g) (x : Homology n X) : push n f x=push n g x :=
  ConcreteCategory.congr_hom (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H R n) x

private theorem sum_parts {M N Z : ModuleCat ℤ} (m : M⊞N ⟶ Z) (x : ↑(M⊞N)) :
    m x = (biprod.inl ≫ m) ((biprod.fst : M⊞N ⟶ M) x) + (biprod.inr ≫ m) ((biprod.snd : M⊞N ⟶ N) x) := by
  convert congrArg m (ModuleCat.biprod_inl_fst_add_inr_snd_apply x).symm using 1
  exact (m.hom.map_add _ _).symm

variable (S : Type) [TopologicalSpace S]
def δ := TopCat.mayerVietorisδ (X:=TopCat.of (S × Circle)) R (openU S) (openV S) (cover S) 3 2

private theorem components (w : Homology 2 (W S)) : ∃ y z : Homology 2 S,
    w=push 2 (halfSection S true) y + push 2 (halfSection S false) z := by
  let e := Seed.PageSecondHomology.disjointBiprod (open_piece S true) (open_piece S false)
    (pieces_cover S) (pieces_disjoint S) 2
  let v := e.inv w
  let a := (biprod.fst (X:=Homology 2 (piece S true)) (Y:=Homology 2 (piece S false))) v
  let c := (biprod.snd (X:=Homology 2 (piece S true)) (Y:=Homology 2 (piece S false))) v
  let p (k : Bool) := (base S).comp (ContinuousMap.subtypeVal (piece S k))
  refine ⟨push 2 (p true) a,push 2 (p false) c,?_⟩
  let inc (k : Bool) := ContinuousMap.subtypeVal (piece S k)
  have branches : w = push 2 (inc true) a + push 2 (inc false) c := by
    have e1 := Seed.PageSecondHomology.disjointBiprod_inl (open_piece S true) (open_piece S false) (pieces_cover S) (pieces_disjoint S) 2
    have e2 := Seed.PageSecondHomology.disjointBiprod_inr (open_piece S true) (open_piece S false) (pieces_cover S) (pieces_disjoint S) 2
    change biprod.inl ≫ e.hom=push 2 (inc true) at e1
    change biprod.inr ≫ e.hom=push 2 (inc false) at e2
    have parts := sum_parts e.hom v
    rw [e1,e2] at parts
    exact (e.toLinearEquiv.apply_symm_apply w).symm.trans parts
  rw [branches,←comp,←comp]
  exact congrArg₂ (·+·) (htpy 2 (piece_contract S true) a) (htpy 2 (piece_contract S false) c)

private theorem part_base (p : Bool) (h : Homology 2 S) : push 2 (base S) (push 2 (halfSection S p) h)=h := by
  rw [←comp]
  change (integralHomology 2).map (𝟙 (TopCat.of S)) h = h
  rw [(integralHomology 2).map_id]; rfl

/-- Every Mayer–Vietoris boundary has zero projection back to the base,
including when the base itself has nontrivial third homology. -/
theorem base_boundary {X : Type} [TopologicalSpace X] {U V : Set X} (u : IsOpen U) (v : IsOpen V)
    (cover : U∪V=univ) (n m : ℕ) (nm : m+1=n) (x : Homology n X) :
    push m (ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V)))
      (TopCat.mayerVietorisδ (X:=TopCat.of X) R u v cover n m nm x)=0 := by
  let l := ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))
  let r := ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V))
  let M := SSet.mayerVietorisToBiprod R (TopCat.toSSet.map (TopCat.ofHom l)) (TopCat.toSSet.map (TopCat.ofHom r)) m
  let fst := biprod.fst (X:=(integralHomology m).obj (TopCat.of U)) (Y:=(integralHomology m).obj (TopCat.of V))
  let d := TopCat.mayerVietorisδ (X:=TopCat.of X) R u v cover n m nm
  have zero := ConcreteCategory.congr_hom (TopCat.mayerVietorisδ_toBiprod (X:=TopCat.of X) R u v cover n m nm) x
  change M (d x)=0 at zero
  have e := ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_fst R (TopCat.toSSet.map (TopCat.ofHom l))
    (TopCat.toSSet.map (TopCat.ofHom r)) m) (d x)
  change fst (M (d x))=push m l (d x) at e
  exact e.symm.trans ((congrArg fst zero).trans fst.hom.map_zero)

private theorem opposite (x : Homology 3 (S × Circle)) : ∃ u : Homology 2 S,
    δ S x=push 2 (halfSection S true) u - push 2 (halfSection S false) u := by
  obtain ⟨a,b,h⟩:=components S (δ S x)
  have tot : push 2 (base S) (δ S x)=0 := by
    let q := ContinuousMap.fst.comp (ContinuousMap.subtypeVal (U S))
    let l := ContinuousMap.inclusion (inter_subset_left (s:=U S) (t:=V S))
    change push 2 (q.comp l) (δ S x)=0
    rw [comp,show push 2 l (δ S x)=0 from base_boundary (openU S) (openV S) (cover S) 3 2 rfl x]
    exact (push 2 q).hom.map_zero
  rw [h,show push 2 (base S) (_+_) = _ from (push 2 (base S)).hom.map_add _ _,part_base,part_base] at tot
  have hb : b = -a := eq_neg_of_add_eq_zero_right tot
  refine ⟨a,?_⟩
  rw [h,hb,show push 2 (halfSection S false) (-a)=_ from (push 2 _).hom.map_neg a]
  exact (sub_eq_add_neg ..).symm

private theorem zero_of_zero (x : Homology 3 (S × Circle)) (hd : δ S x=0)
    (hp : push 3 (ContinuousMap.fst : C(S × Circle,S)) x=0) : x=0 := by
  let i := ContinuousMap.subtypeVal (U S)
  let j := ContinuousMap.subtypeVal (V S)
  let M := SSet.mayerVietorisFromBiprod R (TopCat.toSSet.map (TopCat.ofHom i)) (TopCat.toSSet.map (TopCat.ofHom j)) 3
  have ex : M.hom.range = (δ S).hom.ker :=
    (TopCat.mayerVietoris_exact₃ (X:=TopCat.of (S × Circle)) R (openU S) (openV S) (cover S) 3 2).moduleCat_range_eq_ker
  obtain ⟨t,ht⟩:=ex.symm ▸ (show x∈(δ S).hom.ker from hd)
  let a := (biprod.fst (X:=Homology 3 (U S)) (Y:=Homology 3 (V S))) t
  let b := (biprod.snd (X:=Homology 3 (U S)) (Y:=Homology 3 (V S))) t
  have e1 : biprod.inl ≫ M=push 3 i := SSet.inl_mayerVietorisFromBiprod ..
  have e2 : biprod.inr ≫ M=push 3 j := SSet.inr_mayerVietorisFromBiprod ..
  have h := sum_parts M t
  rw [show M t=x from ht,e1,e2] at h
  let c := sectionAt S 1
  let pr := (ContinuousMap.fst : C(S × Circle,S))
  have a1 := htpy 3 (U_contract S) a
  have a2 := htpy 3 (V_contract S) b
  change push 3 i a=push 3 (c.comp (pr.comp i)) a at a1
  change push 3 j b=push 3 (c.comp (pr.comp j)) b at a2
  have eqn : x = push 3 c (push 3 pr x) := by
    rw [h]
    change push 3 i a + push 3 j b = _
    rw [(push 3 pr).hom.map_add,(push 3 c).hom.map_add]
    exact congrArg₂ (·+·) (a1.trans ((comp 3 _ _ a).trans (congrArg _ (comp 3 _ _ a))))
      (a2.trans ((comp 3 _ _ b).trans (congrArg _ (comp 3 _ _ b))))
  exact eqn.trans ((congrArg (push 3 c) hp).trans (push 3 c).hom.map_zero)

variable {S} (b : C(S,S))
theorem reflection (positive : ∀ a : Homology 2 S,push 2 b a=a) (x : Homology 3 (S × Circle))
    (hx : push 3 (ContinuousMap.fst : C(S × Circle,S)) x=0) : push 3 (inversion b) x= -x := by
  apply eq_neg_of_add_eq_zero_left
  apply zero_of_zero S
  · rw [(δ S).hom.map_add]
    have eqn := ConcreteCategory.congr_hom (TopCat.mayerVietorisδ_naturality (X:=TopCat.of (S × Circle)) R
      (openU S) (openV S) (cover S) (openU S) (openV S) (cover S) (TopCat.ofHom (inversion b))
      (invU b) (invV b) 3 2) x
    change push 2 (invOverlap b) (δ S x)=δ S (push 3 (inversion b) x) at eqn
    rw [←eqn]
    obtain ⟨a,h⟩:=opposite S x
    rw [h,(push 2 (invOverlap b)).hom.map_sub,←comp,←comp,inv_half,inv_half,comp,comp,positive]
    simp only [Bool.not_true,Bool.not_false]
    abel
  · let p := (ContinuousMap.fst : C(S × Circle,S))
    change push 3 p (_+_)=0
    rw [(push 3 p).hom.map_add,←comp,show p.comp (inversion b) = b.comp p from rfl,comp,hx,(push 3 b).hom.map_zero,add_zero]

end EmbeddedSurfaces.Geometry.MeridianBoundary.Sign
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Sign.reflection
