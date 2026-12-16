module

public import Brunnian.Finite.Main
public import Brunnian.Cyclic.Transport

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} {M I : Four} {w : FreeGroup ι}

/-- Corollary 3.4 for the actual interior of the compact exterior, keeping
the prescribed inclusion of the companion exterior pointwise. -/
theorem corollary_3_4_interior [Finite ι] {K : Tubed M} {U D : LinkData ι}
    (P : EssentialInputs) (Q : AxisInputs)
    (S : Satellite K w U D) (h : Hypothesis11 K) (hw : w ≠ 1)
    (hi : I.pts = int4 D.X.pts) :
    ∃ a : Emb K.ext I, a.f = id ∧ CoverConclusion a w := by
  obtain ⟨b,_,inc⟩ := S.companion_group Q P.basis.surgery P.lift.cut h.2.1
  obtain ⟨j,hj,bj⟩ := interior_inclusion D.X P.lift.product hi
  have sub : K.ext.pts ⊆ I.pts := hi.symm ▸ S.companion_inside Q
  obtain ⟨a,e,ha,he⟩ := inc.restrict j hj bj sub
  exact ⟨a,ha,cover_conclusion P K.compact (h.boundary P.lift.cut) h.2.2
    a (b.trans (j.equiv bj).symm) e he hw⟩

theorem LinkData.standard_covers_interior [Finite ι] (U : LinkData ι)
    (R : RecognitionInputs) (C : CoverInputs) (un : Spanned U.L (sphere 4))
    (hi : I.pts = int4 U.X.pts) : StandardCovers I := by
  obtain ⟨j,_,bj⟩ := interior_inclusion U.X R.product hi
  exact StandardCovers.pullback (U.standard_covers R C un).1 j bj C

end Brunnian
