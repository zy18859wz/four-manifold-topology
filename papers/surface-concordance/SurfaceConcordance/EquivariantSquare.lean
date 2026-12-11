import SurfaceConcordance.EquivariantMap
import SurfaceConcordance.CellLocal

/-! The null-square itself lifts. Constancy on its three remaining
sides proves that the selected lifted trace is closed. -/
noncomputable section
namespace SurfaceConcordance.Equivariant
open Topology Sum Cell
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S}
    {f : C(S,X)} {γ : Path f f} (C : SubgroupCover (f v) ⊥)

theorem lift_square (a : Fill (trace γ v)) (l : C(I,C.Total))
    (proj : ∀ s, C.projection (l s) = γ s v) (start : l 0 = C.point) :
    ∃ K : C(I × I,C.Total), (∀ z, C.projection (K z) = square a z) ∧
      (∀ s, K (0,s) = l s) ∧ (∀ s, K (1,s) = C.point) ∧
      (∀ r, K (r,0) = C.point) ∧ (∀ r, K (r,1) = C.point) ∧ l 1 = C.point := by
  obtain ⟨h0,h1,v0,v1⟩ := fits_square γ v a
  have ini (s : I) : square a (0,s) = C.projection (l s) :=
    (h0 s).trans (proj s).symm
  let K := C.covering.liftHomotopy (square a) l ini
  have over (z : I × I) : C.projection (K z) = square a z :=
    congrFun (C.covering.liftHomotopy_lifts (square a) l ini) z
  have left (s : I) : K (0,s) = l s := C.covering.liftHomotopy_zero (square a) l ini s
  have bottom (r : I) : K (r,0) = C.point := by
    have const (t : I) : C.projection (K (t,0)) = f v := (over _).trans (v0 t)
    exact (C.covering.const_of_comp (K.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t => (const s).trans (const t).symm) r 0).trans ((left 0).trans start)
  have right (s : I) : K (1,s) = C.point := by
    have const (t : I) : C.projection (K (1,t)) = f v := (over _).trans (h1 t)
    exact (C.covering.const_of_comp (K.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s t => (const s).trans (const t).symm) s 0).trans (bottom 1)
  have top (r : I) : K (r,1) = C.point := by
    have const (t : I) : C.projection (K (t,1)) = f v := (over _).trans (v1 t)
    exact (C.covering.const_of_comp (K.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t => (const s).trans (const t).symm) r 1).trans (right 1)
  exact ⟨K,over,left,right,bottom,top,(left 1).symm.trans (top 0)⟩

end SurfaceConcordance.Equivariant
