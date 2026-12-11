import SurfaceConcordance.EightSingular
noncomputable section
namespace SurfaceConcordance.SingularTwo
open SignLine FamilyParity Set
open scoped Classical
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type*} [TopologicalSpace B]

/-- Sum of the mod-two cycles given by a family of circle maps. -/
def circuitCycle {ι : Type*} [Fintype ι] (c : ι → C(Round,B)) : cycles B := by
  refine ⟨∑ i,generator ((c i).comp circuit.toContinuousMap),?_⟩
  rw [mem_cycles]
  intro u
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [value_generator]
  change u (c i (circuit 0)) + u (c i (circuit 1)) = 0
  rw [circuit.source,circuit.target,ZModModule.add_self]

def circuitClass {ι : Type*} [Fintype ι] (c : ι → C(Round,B)) : Homology B :=
  QuotientAddGroup.mk (circuitCycle c)

variable {M Y : Type*} [TopologicalSpace M] [T2Space M] {A : M → Y}
    (j : C(B,UnorderedDouble A))

/-- Pull the sign-line orientation cocycle back along j. In particular
j can be the inclusion of a single label locus. -/
def orientation : closed B := by
  let w (e : Edge B) := w1Cochain ((⟨e,rfl,rfl⟩ : Path (e 0) (e 1)).map j.continuous)
  refine ⟨w,(mem_closed _).mpr ?_⟩
  intro σ
  rw [triangleBoundary,map_add,map_add,value_generator,value_generator,value_generator]
  exact w1_cocycle (j.comp (σ.comp triangleMap))

def wOne : Cohomology B := QuotientAddGroup.mk (orientation j)

theorem on_edge {x y : B} (a : Path x y) :
    (orientation j).val a.toContinuousMap = w1Cochain (a.map j.continuous) := by
  obtain ⟨a,rfl,rfl⟩ := a
  rfl

theorem wOne_independent (s : ∀ x : UnorderedDouble A, (frameProjection ⁻¹' {x}) ≃ Fin 2) :
    ∃ w : closed B, (∀ {x y : B} (a : Path x y),w.val a.toContinuousMap =
      transportBit frameCover s (a.map j.continuous)) ∧
      (QuotientAddGroup.mk w : Cohomology B) = wOne j := by
  let u := frameChange s ∘ j
  let w := orientation j + coboundary B u
  refine ⟨w,?_,?_⟩
  · intro x y a
    change (orientation j).val a.toContinuousMap + (u (a 0) + u (a 1)) = _
    rw [on_edge,a.source,a.target,edge_coboundary]
    unfold u
    simp only [Function.comp_apply]
    abel
  · change QuotientAddGroup.mk' (coboundary B).range (orientation j + coboundary B u) = _
    rw [map_add,show (QuotientAddGroup.mk' (coboundary B).range) (coboundary B u) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨u,rfl⟩,add_zero]
    rfl

theorem pairing_wOne {ι : Type*} [Fintype ι] (c : ι → C(Round,B)) :
    pairing (circuitClass c) (wOne j) = ∑ i,w1Circle (j.comp (c i)) := by
  rw [circuitClass,wOne,pairing_mk]
  change value (orientation j).val (∑ i,generator ((c i).comp circuit.toContinuousMap)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_generator]
  apply (on_edge j (circuit.map (c i).continuous)).trans
  exact w1_loop (circuit.map (j.comp (c i)).continuous)

end SurfaceConcordance.SingularTwo
