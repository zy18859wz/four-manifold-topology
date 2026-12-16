module

public import Brunnian.Appendix.Comparison
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Sliding a normal circle along a connected component

Comparison at one point and a translation along the plane of the chart
make the local-generator predicate locally constant. The proof works for
any cover by pair charts, even without a choice of normal framing.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.PairChart
open Set Function Topology Filter ContinuousMap

variable {n m : ℕ} {L : Link n m} (A B : PairChart L)
    {b : L.Complement} {μ : FundamentalGroup L.Complement b}

def shift (u : E n) : PairChart L where
  a := A.a ∘ (Homeomorph.addRight (u, (0 : ℝ × ℝ)))
  op := A.op.comp (Homeomorph.addRight _).isOpenEmbedding
  pair := by
    intro x y
    change A.a (x+u,y+0) ∈ L.support ↔ y = 0
    rw [add_zero,A.pair]

theorem slide (u : E n) : A.incl.Homotopic (A.shift u).incl := by
  let H (z : unitInterval × Hollow n) : Hollow n :=
    ⟨(z.2.val.1 + z.1.val • u,z.2.val.2),z.2.property⟩
  have h : Continuous H := by
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨⟨⟨A.incl ∘ H,A.incl.continuous.comp h⟩,?_,?_⟩⟩
  · intro x
    change A.incl (H (0,x)) = A.incl x
    congr 1
    apply Subtype.ext
    simp [H]
  · intro x
    apply Subtype.ext
    change A.a (x.val.1+(1:ℝ) • u,x.val.2) = A.a (x.val.1+u,x.val.2+0)
    rw [one_smul,add_zero]

theorem overlapping (h : B.a 0 ∈ range A.a) :
    LocalGenerator A.incl b μ ↔ LocalGenerator B.incl b μ := by
  obtain ⟨⟨u,v⟩,e⟩ := h
  have q : v = 0 := (A.pair u v).mp (e.symm ▸ (B.pair 0 0).mpr rfl)
  subst v
  have h' : (A.shift u).a 0 = B.a 0 := by
    change A.a (0+(u,0)) = _
    rw [zero_add,e]
  exact ⟨fun w => (A.shift u).changeChart B h' (w.homotopic (A.slide u)),
    fun w => (B.changeChart (A.shift u) h'.symm w).homotopic (A.slide u).symm⟩

theorem sameComponent {i : Fin m} (hn : 1 ≤ n) (hA : A.a 0 ∈ L.component i)
    (hB : B.a 0 ∈ L.component i) (charts : ∀ p ∈ L.component i, ∃ C : PairChart L, C.a 0 = p) :
    LocalGenerator A.incl b μ ↔ LocalGenerator B.incl b μ := by
  let _ : ConnectedSpace ↥(L.component i) :=
    isConnected_iff_connectedSpace.mp (L.component_connected hn i)
  choose C hC using (show ∀ p : ↥(L.component i), ∃ C : PairChart L, C.a 0 = p.val from
    fun p => charts _ p.property)
  let f (p : ↥(L.component i)) := LocalGenerator (C p).incl b μ
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have s : ∀ᶠ y : ↥(L.component i) in 𝓝 x, y.val ∈ range (C x).a :=
      (continuous_subtype_val.continuousAt.eventually
        ((C x).op.isOpen_range.eventually_mem (show x.val ∈ range (C x).a from ⟨0,hC x⟩)))
    exact s.mono fun y hy => propext ((C x).overlapping (C y) (hC y ▸ hy)).symm
  have e := hf.apply_eq_of_preconnectedSpace ⟨A.a 0,hA⟩ ⟨B.a 0,hB⟩
  exact (A.overlapping (C ⟨_,hA⟩) ⟨0,(hC ⟨_,hA⟩).symm⟩).trans
    ((iff_of_eq e).trans (B.overlapping (C ⟨_,hB⟩) ⟨0,(hC ⟨_,hB⟩).symm⟩).symm)

end Brunnian.Appendix.PairChart
