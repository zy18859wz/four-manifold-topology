import SeedOddHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import EmbeddedSurfaces.Surface.FillEssential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The filling-chain curves themselves form an integral homology basis. -/
noncomputable section
open Set Function Topology ContinuousMap CategoryTheory
open scoped BigOperators Matrix
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace Integral
def generator := circleWinding.symm 1

theorem homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f h : C(X,Y)}
    (H : f.Homotopy h) (v : Homology 1 X) : hOne f v=hOne h v :=
  ConcreteCategory.congr_hom (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=TopCat.ofHom f) (g:=TopCat.ofHom h) H (ModuleCat.of ℤ ℤ) 1) v

private theorem zero_of_null {f : C(Circle,Circle)} (h : f.Nullhomotopic) :
    circleWinding (hOne f generator)=0 := by
  obtain ⟨p,⟨H⟩⟩:=h
  rw [homotopy H,hOne_const,map_zero]

def test {g : ℕ} (k : Fin (2*g)) : C(surface g,Circle) :=
  let i : Fin g:=⟨k.val/2,by have:=k.isLt; omega⟩
  if k.val%2=0 then Cycles.horizontal i else SeamTest.phase i

def intersection (g : ℕ) : Matrix (Fin (2*g)) (Fin (2*g)) ℤ := fun k l =>
  circleWinding (hOne ((test k).comp (curve l)) generator)

theorem diagonal {g : ℕ} (k : Fin (2*g)) : intersection g k k=1 := by
  unfold intersection test curve
  split
  · have diag (i : Fin g) : (Cycles.horizontal i).comp (Cycles.holeCycle i)=ContinuousMap.id _ :=
      ext (Cycles.horizontal_hole_self i)
    rw [diag,hOne_id, generator,LinearEquiv.apply_symm_apply]
  · rw [homotopy (SeamTest.gap_homotopy _),hOne_id,generator,LinearEquiv.apply_symm_apply]

private theorem horizontal_gap {g : ℕ} {i j : Fin g} (h : i≤j) :
    ((Cycles.horizontal i).comp (gap j).seam)=ContinuousMap.const _ 1 := by
  apply ContinuousMap.ext; intro z
  have h1:=((gap j).seam_range ((gap j).seam z)).mp (mem_range_self z)
  rw [gap_lo] at h1
  have hi : center i≤center j := by
    rcases h.lt_or_eq with l|r
    · linarith [Cycles.gap l]
    · rw [r]
  let x:=((gap j).seam z).val.1
  have lo : 1≤x-center i := by have hx : center j+1≤x := h1.2.1
                               linarith
  have cap : Cycles.capHeight (x-center i)=0 := by
    apply Real.sqrt_eq_zero_of_nonpos
    nlinarith [sq_nonneg (x-center i-1)]
  apply Subtype.ext
  change Complex.mk (Cycles.clip 1 (x-center i)) (Cycles.clip (Cycles.capHeight (x-center i)) _)=1
  rw [cap]
  change Complex.mk (Cycles.clip 1 (x-center i)) (Cycles.clip 0 ((gap j).seam z).val.2.1)=1
  rw [h1.1]; norm_num [Cycles.clip,min_eq_right lo] <;> rfl

theorem triangular (g : ℕ) : (intersection g).IsLowerTriangular := by
  intro k l h
  change k<l at h
  let i : Fin g:=⟨k.val/2,by have:=k.isLt; omega⟩
  let j : Fin g:=⟨l.val/2,by have:=l.isLt; omega⟩
  change k.val<l.val at h
  by_cases a : k.val%2=0 <;> by_cases b : l.val%2=0 <;> simp only [intersection,test,curve,a,b,ite_true,ite_false]
  · have ne : i≠j := by apply Fin.val_ne_iff.mp; dsimp [i,j]; omega
    obtain ⟨z,c⟩:=Cycles.horizontal_hole_other ne
    have eqn : (Cycles.horizontal i).comp (Cycles.holeCycle j)=ContinuousMap.const _ z := ext c
    rw [eqn,hOne_const,map_zero]
  · have lo : i≤j := by change k.val/2≤l.val/2; omega
    rw [horizontal_gap lo,hOne_const,map_zero]
  · have ne : i≠j := by apply Fin.val_ne_iff.mp; dsimp [i,j]; omega
    apply zero_of_null (Degree.misses _ _)
    intro z eqn
    exact (Set.disjoint_left.mp (holes_disjoint ne)) (SeamTest.fiber i _ eqn) (mem_range_self z)
  · have ne : i.val≠j.val := by change k.val/2≠l.val/2; omega
    have nex : i.val≠j.val+1 := by change k.val/2≠l.val/2+1; omega
    apply zero_of_null (Degree.misses _ _)
    intro z eqn
    exact (Set.disjoint_left.mp (holes_gaps_disjoint ne nex)) (SeamTest.fiber i _ eqn) (mem_range_self z)

private def writeAdd (g : ℕ) : (Fin (2*g) → ℤ) →+ Homology 1 (surface g) where
  toFun x := ∑ k, x k • hOne (curve k) generator
  map_zero' := by simp
  map_add' x y := by
    change (∑ k, (x k+y k) • _)=_
    rw [←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; exact add_zsmul .. 
def write (g : ℕ) : (Fin (2*g)→ℤ) →ₗ[ℤ] Homology 1 (surface g) :=
  { writeAdd g with
    map_smul' := fun n x => ((writeAdd g).map_zsmul n x).trans
      (int_smul_eq_zsmul (Homology 1 (surface g)).isModule n _).symm }
def read (g : ℕ) : Homology 1 (surface g) →ₗ[ℤ] (Fin (2*g)→ℤ) :=
  LinearMap.pi (fun k => circleWinding.toLinearMap.comp (hOne (test k)))

theorem pairing (g : ℕ) (x : Fin (2*g)→ℤ) : read g (write g x)=(intersection g)*ᵥ x := by
  ext i
  change circleWinding (hOne (test i) (∑ k, x k • hOne (curve k) generator))=∑ k, intersection g i k*x k
  rw [map_sum,map_sum]; apply Finset.sum_congr rfl; intro k _
  rw [map_zsmul,map_zsmul, intersection, hOne_comp, zsmul_eq_mul,mul_comm]; rfl

theorem determinant (g : ℕ) : (intersection g).det=1 := by
  rw [Matrix.det_of_isLowerTriangular _ (triangular g)]; simp [diagonal]

theorem bijective (g : ℕ) (hg : 0<g) : Bijective (write g) := by
  let A:=intersection g
  have hdet : IsUnit A.det := by rw [show A.det=1 from determinant g]; exact isUnit_one
  have onto : Surjective (fun v => read g (write g v)) := by
    intro v; refine ⟨A⁻¹ *ᵥ v,?_⟩
    change read g (write g (A⁻¹ *ᵥ v))=v
    rw [pairing,Matrix.mulVec_mulVec,show intersection g * A⁻¹=1 from Matrix.mul_nonsing_inv A hdet,Matrix.one_mulVec]
  have ronto : Surjective (read g) := fun y => by obtain ⟨x,e⟩:=onto y; exact ⟨write g x,e⟩
  let e:=Cycles.firstHomology g hg
  have ie := IsNoetherian.injective_of_surjective_endomorphism ((read g).comp e.symm.toLinearMap) (ronto.comp e.symm.surjective)
  have injR : Injective (read g) := by
    intro x y h; apply e.injective; apply ie
    change read g (e.symm (e x))=read g (e.symm (e y)); simpa using h
  constructor
  · intro a b e'
    apply (Matrix.mulVec_injective_of_det_ne_zero hdet.ne_zero)
    change intersection g *ᵥ a=intersection g *ᵥ b
    rw [←pairing,←pairing,e']
  · intro x; obtain ⟨v,hv⟩:=onto (read g x)
    exact ⟨v,injR hv⟩

end Integral
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Integral.determinant
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Integral.bijective
