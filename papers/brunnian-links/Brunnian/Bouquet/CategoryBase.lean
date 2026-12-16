module

public import Brunnian.Bouquet.Cluster
public import Brunnian.Bouquet.Graph
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Homotopy invariance and a lower bound for normalized category

Pulling back a categorical open set along a homotopy equivalence gives
a categorical open set. The lower bound on a wedge follows by retracting
onto any of its circle factors and computing the winding number.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Appendix Set Function Topology unitInterval ContinuousMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem categorical_pull (e : X ≃ₕ Y) {A : Set Y} (h : Categorical A) :
    Categorical (e.toFun ⁻¹' A) := by
  refine ⟨h.1.preimage e.continuous, ?_⟩
  let i : C(↥(e.toFun ⁻¹' A),X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨x, hx⟩ := (h.2.comp_left (e.toFun.restrictPreimage A)).comp_right e.invFun
  exact ⟨x, (e.left_inv.symm.comp (Homotopic.refl i)).trans hx⟩

theorem categoryOne_pull (e : X ≃ₕ Y) (h : CategoryOne Y) : CategoryOne X := by
  obtain ⟨h0, A, B, hA, hB, cover⟩ := h
  refine ⟨mt e.contractibleSpace_iff.mp h0, e.toFun ⁻¹' A, e.toFun ⁻¹' B,
    categorical_pull e hA, categorical_pull e hB, ?_⟩
  rw [← preimage_union, cover, preimage_univ]

theorem categoryOne_homotopy_iff (e : X ≃ₕ Y) : CategoryOne X ↔ CategoryOne Y :=
  ⟨categoryOne_pull e.symm, categoryOne_pull e⟩

theorem circle_noncontractible : ¬ ContractibleSpace Circle := by
  intro h
  let _ := AddCircle.homeomorphCircle'.contractibleSpace
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  let e := AddCircle.windingNumberIso (0 : AddCircle (2 * Real.pi))
  have he : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd 1 :=
    e.symm.injective (Subsingleton.elim _ _)
  exact zero_ne_one (Multiplicative.ofAdd.injective he)

theorem Wedge.noncontractible (x : X) {ι : Type} (i : ι) : ¬ ContractibleSpace (Wedge x ι) := by
  intro h
  let r : C(Wedge x ι,Circle) := ⟨fun z => z.val.2 i, by fun_prop⟩
  have hr : r.comp (loop x i) = ContinuousMap.id Circle := ContinuousMap.ext (loop_self x i)
  apply circle_noncontractible
  rw [contractible_iff_id_nullhomotopic, ← hr]
  exact ((id_nullhomotopic (Wedge x ι)).comp_left (loop x i)).comp_right r

/-- An open neighbourhood with a contraction in the ambient space
that fixes the marked point throughout. -/
structure Shrink (x : X) where
  domain : Set X
  isOpen : IsOpen domain
  base : x ∈ domain
  move : I × X → X
  continuous : ContinuousOn move (Prod.snd ⁻¹' domain)
  start : ∀ y ∈ domain, move (0,y) = y
  finish : ∀ y ∈ domain, move (1,y) = x
  fixed : ∀ t : I, move (t,x) = x

variable {x : X}

theorem Shrink.categorical (h : Shrink x) : Categorical h.domain := by
  let f : I × h.domain → I × X := fun z => (z.1,z.2.val)
  have hc : Continuous (h.move ∘ f) :=
    h.continuous.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) (fun z => z.2.property)
  exact ⟨h.isOpen, x, ⟨⟨⟨_,hc⟩, fun y => h.start y.val y.property,
    fun y => h.finish y.val y.property⟩⟩⟩

def TwoPatches (x : X) : Prop :=
  ∃ a b : Shrink x, ∀ z : X, z ∈ a.domain ∨ z ∈ b.domain

theorem TwoPatches.categoryOne (h : TwoPatches x) (hne : ¬ ContractibleSpace X) :
    CategoryOne X := by
  obtain ⟨a, b, cover⟩ := h
  exact ⟨hne, a.domain, b.domain, a.categorical, b.categorical, eq_univ_of_forall cover⟩

end Brunnian.Bouquet
