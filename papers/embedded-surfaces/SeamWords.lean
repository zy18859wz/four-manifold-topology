import EvenSeam
import EmbeddedSurfaces.Algebra.BoundaryPair

/-! Two-letter evaluations of the oriented seam words in the even and
odd genus constructions. The first handle pair is retained. -/
namespace EmbeddedSurfaces.SeamWords
open FreeBoundary
open scoped commutatorElement
variable {H : Type*} [Group H]

private theorem first_handle {r : ℕ} (A B : Fin (r+1) → H)
    {x y : H} (hx : A 0=x) (hy : B 0=y)
    (rest : ∀ i : Fin r, A i.succ=1 ∧ B i.succ=1) :
    (List.ofFn fun i => ⁅A i,B i⁆).prod = ⁅x,y⁆ := by
  rw [List.ofFn_succ]
  simp [hx,hy,fun i => (rest i).1,fun i => (rest i).2,commutatorElement_def]

theorem evenImage (r : ℕ) (f : EvenSeam.F (r+1) →* H) (x y : H)
    (hx : f (FreeGroup.of (0,true))=x) (hy : f (FreeGroup.of (0,false))=y)
    (other : ∀ j : Fin (r+1) × Bool, j ≠ (0,true) → j ≠ (0,false) → f (FreeGroup.of j)=1) :
    f (EvenSeam.seam (r+1)) = ⁅x,y⁆ := by
  simp only [EvenSeam.seam,map_list_prod,List.map_ofFn,Function.comp_def,map_commutatorElement]
  apply first_handle (fun i => f (EvenSeam.a i)) (fun i => f (EvenSeam.b i)) hx hy
  intro i
  exact ⟨other _ (by simp) (by simp),other _ (by simp) (by simp)⟩

theorem oddImage (r : ℕ) (f : SurfaceFree (r+1) →* H) (x y : H)
    (hx : f (FreeGroup.of (.a 0))=x) (hy : f (FreeGroup.of (.b 0))=y)
    (other : ∀ j : Letter (r+1), j ≠ .a 0 → j ≠ .b 0 → f (FreeGroup.of j)=1) :
    f (secondBoundary (r+1)) = ⁅x,y⁆⁻¹ := by
  simp only [secondBoundary,map_inv,map_mul,map_list_prod,List.map_ofFn,Function.comp_def,
    map_commutatorElement,firstBoundary,other .c (by simp) (by simp),mul_one]
  apply congrArg Inv.inv
  apply first_handle (fun i => f (FreeGroup.of (.a i))) (fun i => f (FreeGroup.of (.b i))) hx hy
  intro i
  exact ⟨other _ (by simp) (by simp),other _ (by simp) (by simp)⟩

#print axioms evenImage
#print axioms oddImage
end EmbeddedSurfaces.SeamWords
