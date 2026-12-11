import SurfaceConcordance.RaisedLocus
import SurfaceConcordance.SignedTarget
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! The additional coordinate of Qiao's label for a raised pair. The two
paths are arbitrary paths in the product of the spatial cover and the real
line, from one chosen basepoint to the two lifted preimages. The winding
number is that of their actual projected circle loop. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Set Topology
abbrev Circle := AddCircle (1:ℝ)
variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace E]
    (A : C(M,X × I)) (h : C(M,ℝ)) (s : Small h)
    (p : C(E,X)) (v : E) (L : C(M,E)) (hL : ∀ z, p (L z) = (A z).1)

/-- The product projection in the spatial coordinates, omitting the clock. -/
def productProjection : C(E × ℝ,X × Circle) :=
  ⟨fun u => (p u.1,u.2),(p.continuous.comp continuous_fst).prodMk
    ((AddCircle.isCoveringMap_coe (1:ℝ)).continuous.comp continuous_snd)⟩

theorem covering_prod {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    {f : E → X} {g : T → U} (hf : IsCoveringMap f) (hg : IsCoveringMap g) :
    IsCoveringMap (Prod.map f g) := by
  rintro ⟨x,y⟩
  let R := f ⁻¹' {x}
  let S := g ⁻¹' {y}
  obtain ⟨d,A,hx,opA,opA',a,ha⟩ := hf x
  obtain ⟨d',B,hy,opB,opB',b,hb⟩ := hg y
  haveI : DiscreteTopology R := d
  haveI : DiscreteTopology S := d'
  let e := (Homeomorph.Set.prod (f ⁻¹' A) (g ⁻¹' B)).trans ((a.prodCongr b).trans
    ((Homeomorph.prodProdProdComm A R B S).trans
      ((Homeomorph.Set.prod A B).symm.prodCongr (Homeomorph.refl (R × S)))))
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=R × S)
  refine ⟨inferInstance,A ×ˢ B,⟨hx,hy⟩,opA.prod opB,opA'.prod opB',e,?_⟩
  intro z
  exact Prod.ext (ha ⟨z.val.1,z.property.1⟩) (hb ⟨z.val.2,z.property.2⟩)

theorem productProjection_covering (hp : IsCoveringMap (p : E → X)) :
    IsCoveringMap (productProjection p : E × ℝ → X × Circle) :=
  covering_prod hp (AddCircle.isCoveringMap_coe (1:ℝ))

def productLift : C(M,E × ℝ) := L.prodMk h

include hL in
theorem productLift_projects (z : M) :
    productProjection p (productLift h L z) = (circleMap A h z).1 := Prod.ext (hL z) rfl

variable (q : OrderedDouble (circleMap A h))

include hL in
theorem product_pair_eq :
    productProjection p (productLift h L q.val.1) = productProjection p (productLift h L q.val.2) :=
  (productLift_projects A h p L hL _).trans ((congrArg Prod.fst q.property.2).trans
    (productLift_projects A h p L hL _).symm)

variable (a : Path (v,(0:ℝ)) (productLift h L q.val.1))
    (b : Path (v,(0:ℝ)) (productLift h L q.val.2))

def productLoop : Path (productProjection p (v,0)) (productProjection p (v,0)) :=
  (a.map (productProjection p).continuous).trans
    ((b.map (productProjection p).continuous).cast rfl (product_pair_eq A h p L hL q)).symm

def realLoop : Path (0:ℝ) 0 :=
  (a.map continuous_snd).trans ((b.map continuous_snd).cast rfl
    (((circleMap_eq A h s _ _).mp q.property.2).2)).symm

theorem circle_loop_lift :
    ((↑) : ℝ → Circle) ∘ realLoop A h s v L q a b =
      ⇑((productLoop A h p v L hL q a b).map continuous_snd) := by
  funext t
  change ((realLoop A h s v L q a b).map (AddCircle.isCoveringMap_coe (1:ℝ)).continuous) t = _
  rw [productLoop,Path.map_trans]
  let α := a.map (continuous_snd : Continuous (Prod.snd : E × ℝ → ℝ))
  let β := ((b.map (continuous_snd : Continuous (Prod.snd : E × ℝ → ℝ))).cast rfl
    (((circleMap_eq A h s _ _).mp q.property.2).2)).symm
  exact congrArg (fun l : Path ((0:ℝ) : Circle) ((0:ℝ) : Circle) => l t)
    (Path.map_trans α β (AddCircle.isCoveringMap_coe (1:ℝ)).continuous)

def winding : ℤ :=
  AddCircle.windingNumber (.of (.mk ((productLoop A h p v L hL q a b).map continuous_snd)))

include s in
theorem winding_zero : winding A h p v L hL q a b = 0 := by
  let γ := realLoop A h s v L q a b
  have he := AddCircle.windingNumber_eq_div ((productLoop A h p v L hL q a b).map continuous_snd)
    γ.toContinuousMap (circle_loop_lift A h s p v L hL q a b)
  change (winding A h p v L hL q a b : ℝ) = (γ 1 - γ 0) / (1:ℝ) at he
  rw [γ.target,γ.source,sub_zero,zero_div] at he
  exact_mod_cast he

variable [PathConnectedSpace E]

/-- Calculate both coordinates from the two actual paths. The first is
the spatial loop class modulo the image subgroup. The second is the
winding number of the projection of the same circuit. -/
def pathIndex : SignedTarget.Index (pointedSubgroup p v) :=
  (label _ (loopFromPaths (FundamentalGroupoid.map p)
     (FundamentalGroupoid.fromPath ⟦a.map continuous_fst⟧)
     (FundamentalGroupoid.fromPath ⟦b.map continuous_fst⟧)
     (congrArg FundamentalGroupoid.mk (congrArg Prod.fst (product_pair_eq A h p L hL q)))),
   winding A h p v L hL q a b)

theorem pathIndex_eq :
    pathIndex A h p v L hL q a b =
    (SpatialCount.mapLabel p v A L hL (orderedCircle A h s q).val, (0:ℤ)) := by
  apply Prod.ext
  · exact (fiberPairLabel_eq_of_paths p v
      (SpatialCount.spatialEq p A L hL (orderedCircle A h s q).val)
      (a.map continuous_fst) (b.map continuous_fst)).symm
  · exact winding_zero A h s p v L hL q a b
end SurfaceConcordance.Raised
