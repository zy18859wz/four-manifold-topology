import SurfaceConcordance.SumGeometry
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits

/-! Ordinary integral singular homology of actual spaces. -/
noncomputable section
namespace SurfaceConcordance
open CategoryTheory AlgebraicTopology Set Topology
universe u

namespace Sum
def integral (n : ℕ) : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor AddCommGrpCat.{u} n).obj (AddCommGrpCat.of (ULift.{u} ℤ))
abbrev Hn (n : ℕ) (X : Type u) [TopologicalSpace X] := (integral n).obj (TopCat.of X)
abbrev H₂ (X : Type u) [TopologicalSpace X] := Hn 2 X

variable {X Y T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

def hm (f : C(X,Y)) : H₂ X →ₗ[ℤ] H₂ Y :=
  ((integral 2).map (TopCat.ofHom f)).hom.toIntLinearMap

theorem hm_comp (f : C(X,Y)) (g : C(Y,T)) :
    hm (g.comp f) = hm g ∘ₗ hm f := by
  unfold hm
  rw [TopCat.ofHom_comp,Functor.map_comp,AddCommGrpCat.hom_comp]; rfl

theorem hm_comp_apply (f : C(X,Y)) (g : C(Y,T)) (a : H₂ X) :
    hm (g.comp f) a = hm g (hm f a) := by rw [hm_comp]; rfl

/-- The ordinary kernel-cokernel fragment when both outside homology
groups vanish. Both middle maps have their actual inclusion sign +. -/
def mv (U V : Set X) : H₂ U × H₂ V →ₗ[ℤ] H₂ X :=
  (hm (inclusion U)).coprod (hm (inclusion V))

/-- A family of open maps whose images partition the indicated open set. -/
def Partition (V : Set X) {ι : Type u} {B : ι → Type u} [∀ i, TopologicalSpace (B i)]
    (j : ∀ i, C(B i,X)) : Prop :=
  (∀ i, IsOpenEmbedding (j i)) ∧ (Pairwise fun i k => Disjoint (range (j i)) (range (j k))) ∧
    (⋃ i, range (j i)) = V

def submap {j : C(Y,X)} {V : Set X} (h : range j ⊆ V) : C(Y,V) :=
  ⟨fun y => ⟨j y,h (mem_range_self _)⟩,j.continuous.subtype_mk _⟩

theorem submap_comp {j : C(Y,X)} {V : Set X} (h : range j ⊆ V) :
    (inclusion V).comp (submap h) = j := rfl

theorem Partition.into {V : Set X} {ι : Type u} {B : ι → Type u} [∀ i, TopologicalSpace (B i)]
    {j : ∀ i, C(B i,X)} (h : Partition V j) (i : ι) : range (j i) ⊆ V := by
  rw [← h.2.2]
  exact subset_iUnion (fun k => range (j k)) i

end Sum
open SurfaceConcordance.Sum

/-- Hatcher §2.2, Mayer–Vietoris, the isomorphism fragment. -/
axiom External.mv_fragment {X : Type u} [TopologicalSpace X] (U V : Set X)
    (opU : IsOpen U) (opV : IsOpen V) (covers : U ∪ V = univ)
    (zero₂ : Subsingleton (Hn 2 ↥(U ∩ V))) (zero₁ : Subsingleton (Hn 1 ↥(U ∩ V))) :
    Function.Bijective (mv U V)

/-- Disjoint union axiom for singular homology, written using the universal
property of a coproduct in the category of abelian groups. -/
axiom External.disjoint_homology {X : Type u} [TopologicalSpace X] {V : Set X}
    {ι : Type u} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] (j : ∀ i, C(B i,X))
    (h : Partition V j) (A : Type u) [AddCommGroup A] (f : ∀ i, H₂ (B i) →ₗ[ℤ] A) :
    ∃! L : H₂ V →ₗ[ℤ] A, ∀ i v, L (hm (submap (h.into i)) v) = f i v

/-- A covering of a disjoint union of open three-sphere collars is again
a disjoint union of such collars. Only vanishing in degrees 1 and 2 is used. -/
axiom External.spherical_collar_homology {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y,X)) (cov : IsCoveringMap (p : Y → X)) {k : ℕ} (U : Fin k → Set X)
    (op : ∀ i, IsOpen (U i)) (disj : Pairwise fun i j => Disjoint (U i) (U j))
    (s : ∀ i, SphericalNeck (U i)) :
    Subsingleton (Hn 2 ↥(p ⁻¹' ⋃ i, U i)) ∧ Subsingleton (Hn 1 ↥(p ⁻¹' ⋃ i, U i))

end SurfaceConcordance
