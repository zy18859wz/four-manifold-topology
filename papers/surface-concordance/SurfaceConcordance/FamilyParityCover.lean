import SurfaceConcordance.FamilyParityChain
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Fintype.BigOperators

/-! Monodromy of the boundary restriction of any double cover. -/
noncomputable section
namespace SurfaceConcordance.FamilyParity
open scoped Classical
open Topology
universe u v
variable {E : Type*} {B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
 (hp : IsCoveringMap p) (s : ∀ x, (p ⁻¹' {x}) ≃ Fin 2)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Naturality of transport under a commuting square of actual covers,
written with the pointwise equivalence on the fiber we need. -/
theorem monodromy_over {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    {q : Y → T} (hq : IsCoveringMap q) (f : C(T,B)) (j : C(Y,E))
    (comm : ∀ y, p (j y) = f (q y)) {x : T}
    (e : (q ⁻¹' {x}) ≃ (p ⁻¹' {f x})) (he : ∀ z, (e z).val = j z.val)
    (a : Path x x) (z : q ⁻¹' {x}) :
    hp.monodromy (Path.Homotopic.Quotient.mk (a.map f.continuous)) (e z) =
      e (hq.monodromy (Path.Homotopic.Quotient.mk a) z) := by
  let l := hq.liftPath a z.val (a.source.trans z.property.symm)
  have proj : q ∘ l = a := hq.liftPath_lifts _ _ _
  have init : l 0 = z.val := hq.liftPath_zero _ _ _
  apply Subtype.ext
  rw [he]
  change _ = j (l 1)
  apply hp.monodromy_eq_apply_one (Γ := j.comp l)
  · funext t
    exact (comm (l t)).trans (congrArg f (congrFun proj t))
  · exact (congrArg j init).trans (he z).symm

/-- A parametrized embedded circle exchanges sheets precisely if the
full inverse image of the embedded circle is connected. -/
theorem circuit_bit [T2Space B] (f : C(Round,B)) (hf : Function.Injective f) :
    transportBit hp s (circuit.map f.continuous) =
      if IsConnected (p ⁻¹' Set.range f) then 1 else 0 := by
  let γ := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let Y := (p ⁻¹' Set.range f)
  let q : Y → Round := γ.symm ∘ (Set.range f).restrictPreimage p
  let x : Round := ((0:ℝ) : Round)
  have hq : IsCoveringMap q := (hp.restrictPreimage _).homeomorph_comp γ.symm
  let j : C(Y,E) := ⟨Subtype.val, continuous_subtype_val⟩
  have comm (y : Y) : p (j y) = f (q y) := by
    exact congrArg Subtype.val (γ.apply_symm_apply ((Set.range f).restrictPreimage p y)).symm
  let e : (q ⁻¹' {x}) ≃ (p ⁻¹' {f x}) :=
    { toFun := fun z => ⟨j z.val,(comm z.val).trans (congrArg f z.property)⟩
      invFun := fun z => ⟨⟨z.val,⟨x,z.property.symm⟩⟩,hf <| (comm _).symm.trans z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let a := s (f x)
  let b := e.trans a
  have hc : IsConnected (p ⁻¹' Set.range f) ↔
      hp.monodromy (Path.Homotopic.Quotient.mk (circuit.map f.continuous)) (a.symm 0) ≠ a.symm 0 := by
    rw [isConnected_iff_connectedSpace, BoundaryParity.circle_connected_iff hq 0 b]
    change hq.monodromy (Path.Homotopic.Quotient.mk circuit) (b.symm 0) ≠ b.symm 0 ↔ _
    have hb : e (b.symm 0) = a.symm 0 := e.apply_symm_apply _
    rw [← hb, monodromy_over hp hq f j comm e (fun _ => rfl)]
    exact not_congr e.injective.eq_iff.symm
  unfold transportBit
  by_cases h : IsConnected (p ⁻¹' Set.range f)
  · rw [ite_eq_left h, ite_eq_right (hc.mp h)]
  · have hret := not_not.mp (mt hc.mpr h)
    rw [ite_eq_right h, ite_eq_left hret]

include hp s in
/-- Any two-sheeted covering of a compact surface, orientable or not,
has an even number of connected boundary restrictions. The only external
mathematical premise is the ordinary fundamental-class boundary statement. -/
theorem boundary_sum_zero (fund : SurfaceFundamentalClass.{u,v})
    [T2Space B] [CompactSpace B] (bdry : Set B) (man : SurfaceBoundary B bdry)
    (ι : Type v) [Fintype ι] (c : ι → C(Round,B))
    (inj : Function.Injective (fun z : ι × Round => c z.1 z.2))
    (exh : ∀ b, b ∈ bdry ↔ ∃ i x, c i x = b) :
    (∑ i, if IsConnected (p ⁻¹' Set.range (c i)) then (1:ZMod 2) else 0) = 0 := by
  obtain ⟨n,σ,rel⟩ := fund B bdry man ι c inj exh
  have he := rel (fun {_ _} a => transportBit hp s a)
  have hi (i : ι) : Function.Injective (c i) := fun x y e =>
    congrArg Prod.snd (inj (a₁ := (i,x)) (a₂ := (i,y)) e)
  simp only [triangle_sum, Finset.sum_const_zero] at he
  simpa only [fun i => circuit_bit hp s (c i) (hi i)] using he

end SurfaceConcordance.FamilyParity
