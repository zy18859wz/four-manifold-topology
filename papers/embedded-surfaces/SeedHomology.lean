import EmbeddedSurfaces.Geometry.SeedMatrix
import EmbeddedSurfaces.Topology.RimIncidence
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic

/-! The integral singular homology classes of the g seams and the g disk
boundaries are a split free subgroup of rank 2g. -/
noncomputable section
open CategoryTheory TauCeti.HurewiczOne
namespace EmbeddedSurfaces.Geometry.Seed

/-- The integral singular first homology of the parameter circle, with its
usual positive angular generator. -/
def circleWinding : Homology 1 Circle ≃ₗ[ℤ] ℤ := by
  let x : Circle := 1
  let e : FundamentalGroup Circle x ≃* Multiplicative ℤ :=
    (MulEquiv.opOp _).trans ((RimIncidence.winding x).op.trans MulOpposite.opMulEquiv.symm)
  exact ((hurewiczHomologyAddEquiv (X := TopCat.of Circle) x).symm.trans
    ((e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm).toAdditive)).toIntLinearEquiv

def hOne {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    Homology 1 X →ₗ[ℤ] Homology 1 Y := ((integralHomology 1).map (TopCat.ofHom f)).hom

theorem hOne_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(X,Y)) (b : C(Y,Z)) (v : Homology 1 X) :
    hOne (b.comp a) v = hOne b (hOne a v) := by
  change ((integralHomology 1).map (TopCat.ofHom a ≫ TopCat.ofHom b)) v = _
  rw [Functor.map_comp]; rfl

theorem hOne_id {X : Type} [TopologicalSpace X] (v : Homology 1 X) :
    hOne (ContinuousMap.id X) v = v := by
  change ((integralHomology 1).map (𝟙 (TopCat.of X))) v = v
  rw [(integralHomology 1).map_id]; rfl

theorem hOne_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) (v : Homology 1 X) :
    hOne (ContinuousMap.const X y) v = 0 := by
  let u := ContinuousMap.const X PUnit.unit
  let w := ContinuousMap.const PUnit y
  have hs : Subsingleton (Homology 1 PUnit) := ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) 1 (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) one_ne_zero)
  change hOne (w.comp u) v = 0
  rw [hOne_comp,Subsingleton.elim (hOne u v) 0,map_zero]

namespace Cycles
private def writeAdd (g : ℕ) : (Index g → ℤ) →+ Homology 1 (surface g) where
  map_zero' := by simp
  toFun v := ∑ i, v i • hOne (curve i) (circleWinding.symm 1)
  map_add' a b := by
    change (∑ i, (a i+b i) • _) = _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro i hi; exact add_zsmul ..
def write (g : ℕ) : (Index g → ℤ) →ₗ[ℤ] Homology 1 (surface g) :=
  { writeAdd g with
    map_smul' := fun n a => ((writeAdd g).map_zsmul n a).trans
      (int_smul_eq_zsmul (Homology 1 (surface g)).isModule n _).symm }

def read (g : ℕ) : Homology 1 (surface g) →ₗ[ℤ] (Index g → ℤ) :=
  LinearMap.pi fun i => circleWinding.toLinearMap.comp (hOne (test i))

theorem pair {g : ℕ} (i j : Index g) : circleWinding (hOne (test i) (hOne (curve j)
    (circleWinding.symm 1))) = if i=j then 1 else 0 := by
  rw [← hOne_comp]
  by_cases h : i=j
  · subst j; simp [diagonal,hOne_id]
  · obtain ⟨c,hc⟩ := off_diagonal h
    simp [h,hc,hOne_const]

/-- A geometric splitting on integral first singular homology. -/
theorem split_rank (g : ℕ) : Function.LeftInverse (read g) (write g) := by
  intro v
  funext i
  change circleWinding (hOne (test i) (∑ j, v j • hOne (curve j) (circleWinding.symm 1))) = v i
  cases i <;> simp [map_sum,pair]

theorem independent (g : ℕ) : Function.Injective (write g) := (split_rank g).injective
end Cycles
end EmbeddedSurfaces.Geometry.Seed
