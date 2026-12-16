module

public import Brunnian.Appendix.NormalPlane

/-!
# Open charts of locally flat pairs

The chart is defined on Euclidean space and has open image in the
sphere. It carries the standard linear subspace exactly to the part
of the link in that image. Its restriction to the punctured model
maps to the literal open complement.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function Topology

structure PairChart {n m : ℕ} (L : Link n m) where
  a : Model n → S (n + 2)
  op : IsOpenEmbedding a
  pair : ∀ u v, a (u,v) ∈ L.support ↔ v = 0

namespace PairChart
variable {n m : ℕ} {L : Link n m} (A : PairChart L)

def incl : C(Hollow n,L.Complement) :=
  ⟨fun x => ⟨A.a x.val,fun h => x.property ((A.pair _ _).mp h)⟩,
   (A.op.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem open_incl : IsOpenEmbedding A.incl := by
  have h : IsOpen {x : Model n | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have q : IsOpen L.supportᶜ := (isClosed_iUnion_of_finite L.component_closed).isOpen_compl
  exact IsOpenEmbedding.of_comp A.incl q.isOpenEmbedding_subtypeVal
    (A.op.comp h.isOpenEmbedding_subtypeVal)

end PairChart
end Brunnian.Appendix
