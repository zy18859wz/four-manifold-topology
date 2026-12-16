module

public import Brunnian.Appendix.PairChart
public import Brunnian.Cyclic.Meridians

/-!
# Generators and based normal circles

The fundamental groupoid convention uses a whisker from the local to
the global basepoint. A geometric meridian is written with the path
in the other direction. The two conventions give the same loops.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function Real CategoryTheory FundamentalGroupoid

section
variable {X : Type} [TopologicalSpace X] {x b : X}

def basing (β : Path b x) : mk x ≅ mk b :=
  (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk β.symm : mk x ⟶ mk b)

theorem based (β : Path b x) (γ : Path x x) :
    (basing β).conj (loopClass γ) = loopClass ((β.trans γ).trans β.symm) := by
  change loopClass (β.symm.symm.trans (γ.trans β.symm)) = _
  rw [Path.symm_symm]
  exact congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_assoc β γ β.symm).symm)

theorem basing_onto (a : mk x ≅ mk b) : ∃ β : Path b x, basing β = a := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient x b from a.hom)
  refine ⟨p.symm,Iso.ext ?_⟩
  change Path.Homotopic.Quotient.mk p.symm.symm = a.hom
  rw [Path.symm_symm]
  exact hp

end

namespace PairChart

open Hollow
variable {n m : ℕ} {L : Link n m} (A : PairChart L)
    {b : L.Complement} {μ : FundamentalGroup L.Complement b}

abbrev foot : L.Complement := A.incl (core n CircleMap.start)

def circle : Path A.foot A.foot :=
  (CircleMap.tour.map (core n).continuous).map A.incl.continuous

theorem circle_eq (t : unitInterval) :
    (A.circle t).val = A.a (0,cos (2*Real.pi*t.val),sin (2*Real.pi*t.val)) :=
  congrArg A.a (turn t)

def Turns (b : L.Complement) (μ : FundamentalGroup L.Complement b) : Prop :=
  ∃ β : Path b A.foot, Signed μ (loopClass ((β.trans A.circle).trans β.symm))

theorem circle_generator :
    ∃ e : Zed ≃* FundamentalGroup (Hollow n) (core n CircleMap.start),
      (FundamentalGroupoid.map A.incl).mapEnd _ (e zGen) = loopClass A.circle := by
  obtain ⟨g,hg⟩ := CircleMap.generator
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv (coreEquiv n)
  let j : CircleMap.model.π ≃* FundamentalGroup (Hollow n) (core n CircleMap.start) :=
    F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk CircleMap.start)
  refine ⟨g.trans j,?_⟩
  rw [MulEquiv.trans_apply,hg]
  rfl

theorem turns_iff : A.Turns b μ ↔ LocalGenerator A.incl b μ := by
  obtain ⟨g,hg⟩ := A.circle_generator
  constructor
  · rintro ⟨β,h⟩
    rw [← based] at h
    rcases h with h|h
    · exact ⟨_,g,basing β, (congrArg (basing β).conj hg).trans h.symm⟩
    · refine ⟨_,(MulEquiv.inv Zed).trans g,basing β,?_⟩
      rw [MulEquiv.trans_apply,MulEquiv.inv_apply,map_inv,map_inv,map_inv,hg,h]
      rfl
  · intro h
    obtain ⟨e,a,q⟩ := h.move (core n CircleMap.start) (joined _)
    obtain ⟨β,rfl⟩ := basing_onto a
    refine ⟨β,?_⟩
    rw [← based,← q,← hg]
    exact ((cyclic_sign e g).map ((FundamentalGroupoid.map A.incl).mapEnd _)).map _

end PairChart
end Brunnian.Appendix
