import OrderedLocal.BoundarySplit
import OrderedLocal.Cover

/-! Ordered face parametrizations for the barycentric cover and its triangle signs. -/
noncomputable section

open CategoryTheory Convexity
open EmbeddedSurfaces.Geometry
set_option backward.isDefEq.respectTransparency false

namespace IndependentOrientation

theorem cover_first (k : ℕ) (x : Simplex (k+1)) :
    boundaryFace (0 : Fin (k+3)) x ∈ Cover.U (k+1) := by
  change (x.map (0 : Fin (k+3)).succAbove).weights 0 < 1
  rw [StdSimplex.weights_map_succAbove_self]
  exact zero_lt_one

theorem cover_others (k : ℕ) (i : Fin (k+2)) (x : Simplex (k+1)) :
    boundaryFace i.succ x ∈ Cover.V (k+1) := by
  refine ⟨i, ?_⟩
  change (x.map i.succ.succAbove).weights i.succ < 1 / (((k+1:ℕ):ℝ)+1)
  rw [StdSimplex.weights_map_succAbove_self]
  positivity

/-- Prepending a zero in the geometric equator map agrees, with the given order,
with the singular face opposite vertex zero. -/
theorem cover_equator_face (k : ℕ) (x : Boundary (k+1)) :
    (Cover.equator x).val = boundaryFace (0 : Fin (k+3)) x.val := by
  apply Subtype.ext
  apply StdSimplex.weights_inj.mp
  ext i
  cases i using Fin.cases with
  | zero => exact (StdSimplex.weights_map_succAbove_self _ _).symm
  | succ j =>
    change x.val.weights j = (x.val.map (0 : Fin (k+3)).succAbove).weights j.succ
    exact (StdSimplex.weights_map_succAbove_of_eq (congrFun Fin.succAbove_zero j) x.val).symm

theorem chainMap_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X,Y)) (p : X) :
    (chainMap g).f 0 (TauCeti.pointChain (X := TopCat.of X) ℤ p) =
      TauCeti.pointChain (X := TopCat.of Y) ℤ (g p) :=
  TauCeti.singularChains_map_f_simplexChain (TopCat.ofHom g) _ (1 : ℤ)

/-- In the intersection for the triangle, the equator chain is vertex two minus
vertex one (the images of vertices one and zero of the opposite segment). -/
theorem triangle_equator_chain :
    (chainMap (Cover.equator (k:=1))).f 0 (boundaryChain 0) =
      TauCeti.pointChain (X := TopCat.of ↥(Cover.U 1 ∩ Cover.V 1)) ℤ
          (Cover.equator (intervalVertex 1)) -
      TauCeti.pointChain (X := TopCat.of ↥(Cover.U 1 ∩ Cover.V 1)) ℤ
          (Cover.equator (intervalVertex 0)) := by
  rw [boundaryChain_interval, map_sub, chainMap_point, chainMap_point]

theorem triangle_vertex (i : Fin 2) :
    (Cover.equator (intervalVertex i)).val.val = StdSimplex.single i.succ := by
  rw [cover_equator_face 0 (intervalVertex i)]
  change (boundaryFace (0 : Fin 3) (StdSimplex.single i)).val = _
  rw [boundaryFace_vertex, Fin.succAbove_zero]

theorem triangle_firstFace_boundary :
    (chains ↥(Cover.U 1)).d 1 0 (simplexChain (firstFace (cover_first 0))) =
    (chainMap (ContinuousMap.inclusion (Set.inter_subset_left (s:=Cover.U 1) (t:=Cover.V 1)))).f 0
      (TauCeti.pointChain (X := TopCat.of ↥(Cover.U 1 ∩ Cover.V 1)) ℤ
          (Cover.equator (intervalVertex 1)) -
       TauCeti.pointChain (X := TopCat.of ↥(Cover.U 1 ∩ Cover.V 1)) ℤ
          (Cover.equator (intervalVertex 0))) := by
  rw [← triangle_equator_chain]
  exact (firstFace_boundary Cover.equator (cover_equator_face 0) (cover_first 0)).symm

theorem triangle_equator_augment :
    TauCeti.singularAugment ℤ (TopCat.of ↥(Cover.U 1 ∩ Cover.V 1))
      ((chainMap (Cover.equator (k:=1))).f 0 (boundaryChain 0)) = 0 := by
  rw [triangle_equator_chain, map_sub]
  simp [TauCeti.pointChain]

end IndependentOrientation
